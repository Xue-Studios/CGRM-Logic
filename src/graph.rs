//! Exact Graph Theory & Dependency Verification Engine
//! (Cycle/Deadlock detection, Kahn Topological Sort, Exact Dijkstra Shortest Path).

use std::cmp::Ordering;
use std::collections::{BTreeMap, BinaryHeap, VecDeque};

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EdgeSpec {
    pub from: String,
    pub to: String,
    #[serde(default = "def_weight")]
    pub weight: f64,
}

fn def_weight() -> f64 { 1.0 }

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GraphSpec {
    pub nodes: Vec<String>,
    pub edges: Vec<EdgeSpec>,
    #[serde(default = "def_directed")]
    pub directed: bool,
    #[serde(default)]
    pub start: Option<String>,
    #[serde(default)]
    pub end: Option<String>,
}

fn def_directed() -> bool { true }

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GraphResult {
    pub verdict: String,
    pub is_proved: bool,
    pub node_count: usize,
    pub edge_count: usize,
    pub is_dag: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub topological_order: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cycle_detected: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub shortest_path: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub shortest_distance: Option<f64>,
    pub summary: String,
}

#[derive(Copy, Clone, PartialEq)]
struct State {
    cost: f64,
    node: usize,
}
impl Eq for State {}
impl Ord for State {
    fn cmp(&self, other: &Self) -> Ordering {
        other.cost.total_cmp(&self.cost).then_with(|| self.node.cmp(&other.node))
    }
}
impl PartialOrd for State {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Drops the noise of adding decimals (0.1 + 0.2) and keeps 12 significant digits.
/// Rounding to a fixed number of decimals turned short distances into 0.
fn tidy(d: f64) -> f64 {
    format!("{d:.11e}").parse().unwrap_or(d)
}

pub fn analyze_graph(spec: &GraphSpec) -> Result<GraphResult, String> {
    if spec.nodes.is_empty() || spec.nodes.len() > 128 {
        return Err("Graph supports 1..128 nodes.".into());
    }
    let mut id_map = BTreeMap::new();
    for (i, n) in spec.nodes.iter().enumerate() {
        if id_map.insert(n.clone(), i).is_some() {
            return Err(format!("Node '{n}' appears twice. Give each node once."));
        }
    }
    let n = spec.nodes.len();
    let mut adj: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n];
    let mut indeg = vec![0usize; n];

    for e in &spec.edges {
        let &u = id_map.get(&e.from).ok_or_else(|| format!("Unknown node '{}'.", e.from))?;
        let &v = id_map.get(&e.to).ok_or_else(|| format!("Unknown node '{}'.", e.to))?;
        let w = if e.weight.is_finite() && e.weight >= 0.0 { e.weight } else { return Err("Edge weights must be finite and >= 0.".into()); };
        adj[u].push((v, w));
        indeg[v] += 1;
        if !spec.directed {
            adj[v].push((u, w));
        }
    }

    // Kahn's topological sort + DFS cycle finder (for directed graphs)
    let mut topo_opt = None;
    let mut cycle_opt = None;
    let mut is_dag = false;

    if spec.directed {
        let mut q = VecDeque::new();
        for i in 0..n {
            if indeg[i] == 0 {
                q.push_back(i);
            }
        }
        let mut order = Vec::new();
        let mut deg = indeg.clone();
        while let Some(u) = q.pop_front() {
            order.push(spec.nodes[u].clone());
            for &(v, _) in &adj[u] {
                deg[v] -= 1;
                if deg[v] == 0 {
                    q.push_back(v);
                }
            }
        }
        if order.len() == n {
            is_dag = true;
            topo_opt = Some(order);
        } else {
            // Find exact witness cycle via 3-color DFS
            let mut color = vec![0u8; n]; // 0=white, 1=gray, 2=black
            let mut parent = vec![usize::MAX; n];
            fn dfs(
                u: usize,
                adj: &[Vec<(usize, f64)>],
                color: &mut [u8],
                parent: &mut [usize],
            ) -> Option<(usize, usize)> {
                color[u] = 1;
                for &(v, _) in &adj[u] {
                    if color[v] == 1 {
                        return Some((u, v));
                    }
                    if color[v] == 0 {
                        parent[v] = u;
                        if let Some(hit) = dfs(v, adj, color, parent) {
                            return Some(hit);
                        }
                    }
                }
                color[u] = 2;
                None
            }
            for i in 0..n {
                if color[i] == 0 {
                    if let Some((mut cur, target)) = dfs(i, &adj, &mut color, &mut parent) {
                        let mut cyc = vec![spec.nodes[target].clone()];
                        while cur != target && cur != usize::MAX {
                            cyc.push(spec.nodes[cur].clone());
                            cur = parent[cur];
                        }
                        cyc.push(spec.nodes[target].clone());
                        cyc.reverse();
                        cycle_opt = Some(cyc);
                        break;
                    }
                }
            }
        }
    }

    if spec.start.is_some() != spec.end.is_some() {
        return Err("A shortest path needs both 'start' and 'end'.".into());
    }

    // Exact Dijkstra shortest path when start & end are specified
    let mut sp_opt = None;
    let mut sd_opt = None;
    if let (Some(ref s_name), Some(ref e_name)) = (&spec.start, &spec.end) {
        let &s = id_map.get(s_name).ok_or_else(|| format!("Unknown start node '{s_name}'."))?;
        let &t = id_map.get(e_name).ok_or_else(|| format!("Unknown end node '{e_name}'."))?;
        let mut dist = vec![f64::INFINITY; n];
        let mut prev = vec![usize::MAX; n];
        let mut heap = BinaryHeap::new();
        dist[s] = 0.0;
        heap.push(State { cost: 0.0, node: s });
        while let Some(State { cost, node: u }) = heap.pop() {
            if cost > dist[u] {
                continue;
            }
            if u == t {
                break;
            }
            for &(v, w) in &adj[u] {
                let next = cost + w;
                if next.is_infinite() {
                    return Err("The weights are too large to add up. Use a bigger unit.".into());
                }
                if next < dist[v] {
                    dist[v] = next;
                    prev[v] = u;
                    heap.push(State { cost: next, node: v });
                }
            }
        }
        if dist[t].is_finite() {
            let mut path = Vec::new();
            let mut cur = t;
            while cur != usize::MAX {
                path.push(spec.nodes[cur].clone());
                if cur == s {
                    break;
                }
                cur = prev[cur];
            }
            path.reverse();
            sp_opt = Some(path);
            sd_opt = Some(tidy(dist[t]));
        }
    }

    // The verdict answers the question that was asked: with `start` and `end` it is
    // the path, and a cycle found on the way stays in `cycle_detected`.
    let (verdict, is_proved, summary) = if let (Some(ref sp), Some(d)) = (&sp_opt, sd_opt) {
        (
            "SHORTEST_PATH".into(),
            true,
            format!("Exact shortest path ({d}): {}", sp.join(" -> ")),
        )
    } else if let (Some(s), Some(e)) = (&spec.start, &spec.end) {
        ("NO_PATH".into(), false, format!("There is no path from '{s}' to '{e}'."))
    } else if let Some(ref cyc) = cycle_opt {
        (
            "CYCLE_DETECTED".into(),
            false,
            format!("Dependency deadlock / cycle detected: {}", cyc.join(" -> ")),
        )
    } else if is_dag {
        (
            "ACYCLIC_DAG".into(),
            true,
            format!("Valid DAG (0 cycles). Topological order: {}", topo_opt.as_ref().unwrap().join(" -> ")),
        )
    } else {
        ("ANALYZED".into(), true, "Undirected graph read. Cycles are only searched for in directed graphs; give 'start' and 'end' for a shortest path.".into())
    };

    Ok(GraphResult {
        verdict,
        is_proved,
        node_count: n,
        edge_count: spec.edges.len(),
        is_dag,
        topological_order: topo_opt,
        cycle_detected: cycle_opt,
        shortest_path: sp_opt,
        shortest_distance: sd_opt,
        summary,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graph_cycle_and_dijkstra() {
        let g = GraphSpec {
            nodes: vec!["A".into(), "B".into(), "C".into(), "D".into()],
            edges: vec![
                EdgeSpec { from: "A".into(), to: "B".into(), weight: 2.0 },
                EdgeSpec { from: "B".into(), to: "C".into(), weight: 3.0 },
                EdgeSpec { from: "A".into(), to: "D".into(), weight: 10.0 },
                EdgeSpec { from: "C".into(), to: "D".into(), weight: 1.0 },
            ],
            directed: true,
            start: Some("A".into()),
            end: Some("D".into()),
        };
        let r = analyze_graph(&g).unwrap();
        assert!(r.is_dag);
        assert_eq!(r.shortest_distance, Some(6.0));
        assert_eq!(r.shortest_path.unwrap(), vec!["A", "B", "C", "D"]);
    }
}
