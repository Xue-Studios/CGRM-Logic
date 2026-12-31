//! Pure-Rust deterministic `1600×900` Logic Proof & Verification Sheet PNG renderer.
//!
//! Zero external font or GUI dependencies — crisp embedded 5×7 scientific HUD.

use std::io::BufWriter;

use crate::{LogicOutcome, LogicReport, LogicSpec, Status};

const W: usize = 1600;
const H: usize = 900;

fn set_px(buf: &mut [u8], x: i32, y: i32, rgb: [u8; 3]) {
    if x < 0 || y < 0 || x >= W as i32 || y >= H as i32 {
        return;
    }
    let idx = (y as usize * W + x as usize) * 3;
    buf[idx] = rgb[0];
    buf[idx + 1] = rgb[1];
    buf[idx + 2] = rgb[2];
}

fn fill_rect(buf: &mut [u8], x0: i32, y0: i32, x1: i32, y1: i32, rgb: [u8; 3]) {
    for y in y0.max(0)..y1.min(H as i32) {
        for x in x0.max(0)..x1.min(W as i32) {
            set_px(buf, x, y, rgb);
        }
    }
}

fn stroke_rect(buf: &mut [u8], x0: i32, y0: i32, x1: i32, y1: i32, rgb: [u8; 3]) {
    for x in x0..=x1 {
        set_px(buf, x, y0, rgb);
        set_px(buf, x, y1, rgb);
    }
    for y in y0..=y1 {
        set_px(buf, x0, y, rgb);
        set_px(buf, x1, y, rgb);
    }
}

fn draw_line(buf: &mut [u8], x0: f64, y0: f64, x1: f64, y1: f64, thick: i32, rgb: [u8; 3]) {
    let steps = ((x1 - x0).hypot(y1 - y0).ceil() as i32).max(1);
    for s in 0..=steps {
        let t = s as f64 / steps as f64;
        let cx = (x0 + (x1 - x0) * t).round() as i32;
        let cy = (y0 + (y1 - y0) * t).round() as i32;
        for dy in -thick..=thick {
            for dx in -thick..=thick {
                if dx * dx + dy * dy <= thick * thick + 1 {
                    set_px(buf, cx + dx, cy + dy, rgb);
                }
            }
        }
    }
}

fn fill_circle(buf: &mut [u8], cx: i32, cy: i32, r: i32, rgb: [u8; 3]) {
    for dy in -r..=r {
        for dx in -r..=r {
            if dx * dx + dy * dy <= r * r {
                set_px(buf, cx + dx, cy + dy, rgb);
            }
        }
    }
}

fn glyph_5x7(c: char) -> [u8; 7] {
    match c.to_ascii_uppercase() {
        'A' => [0b01110, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001, 0b10001],
        'B' => [0b11110, 0b10001, 0b10001, 0b11110, 0b10001, 0b10001, 0b11110],
        'C' => [0b01111, 0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b01111],
        'D' => [0b11110, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b11110],
        'E' => [0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b11111],
        'F' => [0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b10000],
        'G' => [0b01111, 0b10000, 0b10000, 0b10011, 0b10001, 0b10001, 0b01110],
        'H' => [0b10001, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001, 0b10001],
        'I' => [0b01110, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110],
        'J' => [0b00111, 0b00010, 0b00010, 0b00010, 0b10010, 0b10010, 0b01100],
        'K' => [0b10001, 0b10010, 0b10100, 0b11000, 0b10100, 0b10010, 0b10001],
        'L' => [0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b11111],
        'M' => [0b10001, 0b11011, 0b10101, 0b10101, 0b10001, 0b10001, 0b10001],
        'N' => [0b10001, 0b11001, 0b10101, 0b10011, 0b10001, 0b10001, 0b10001],
        'O' => [0b01110, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110],
        'P' => [0b11110, 0b10001, 0b10001, 0b11110, 0b10000, 0b10000, 0b10000],
        'Q' => [0b01110, 0b10001, 0b10001, 0b10001, 0b10101, 0b10010, 0b01101],
        'R' => [0b11110, 0b10001, 0b10001, 0b11110, 0b10100, 0b10010, 0b10001],
        'S' => [0b01111, 0b10000, 0b10000, 0b01110, 0b00001, 0b00001, 0b11110],
        'T' => [0b11111, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100],
        'U' => [0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110],
        'V' => [0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01010, 0b00100],
        'W' => [0b10001, 0b10001, 0b10001, 0b10101, 0b10101, 0b11011, 0b10001],
        'X' => [0b10001, 0b10001, 0b01010, 0b00100, 0b01010, 0b10001, 0b10001],
        'Y' => [0b10001, 0b10001, 0b01010, 0b00100, 0b00100, 0b00100, 0b00100],
        'Z' => [0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b10000, 0b11111],
        '0' => [0b01110, 0b10011, 0b10101, 0b10101, 0b11001, 0b10001, 0b01110],
        '1' => [0b00100, 0b01100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110],
        '2' => [0b01110, 0b10001, 0b00001, 0b00110, 0b01000, 0b10000, 0b11111],
        '3' => [0b11110, 0b00001, 0b00001, 0b01110, 0b00001, 0b00001, 0b11110],
        '4' => [0b00010, 0b00110, 0b01010, 0b10010, 0b11111, 0b00010, 0b00010],
        '5' => [0b11111, 0b10000, 0b11110, 0b00001, 0b00001, 0b10001, 0b01110],
        '6' => [0b01110, 0b10000, 0b11110, 0b10001, 0b10001, 0b10001, 0b01110],
        '7' => [0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b01000, 0b01000],
        '8' => [0b01110, 0b10001, 0b10001, 0b01110, 0b10001, 0b10001, 0b01110],
        '9' => [0b01110, 0b10001, 0b10001, 0b01111, 0b00001, 0b00001, 0b01110],
        '.' => [0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b01100, 0b01100],
        ',' => [0b00000, 0b00000, 0b00000, 0b00000, 0b00100, 0b00100, 0b01000],
        ':' => [0b00000, 0b01100, 0b01100, 0b00000, 0b01100, 0b01100, 0b00000],
        '-' => [0b00000, 0b00000, 0b00000, 0b11111, 0b00000, 0b00000, 0b00000],
        '+' => [0b00000, 0b00100, 0b00100, 0b11111, 0b00100, 0b00100, 0b00000],
        '/' => [0b00001, 0b00010, 0b00100, 0b00100, 0b01000, 0b10000, 0b00000],
        '(' => [0b00010, 0b00100, 0b01000, 0b01000, 0b01000, 0b00100, 0b00010],
        ')' => [0b01000, 0b00100, 0b00010, 0b00010, 0b00010, 0b00100, 0b01000],
        '!' => [0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00000, 0b00100],
        '&' => [0b01100, 0b10010, 0b10100, 0b01000, 0b10101, 0b10010, 0b01101],
        '|' => [0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100],
        '=' => [0b00000, 0b00000, 0b11111, 0b00000, 0b11111, 0b00000, 0b00000],
        '<' => [0b00010, 0b00100, 0b01000, 0b10000, 0b01000, 0b00100, 0b00010],
        '>' => [0b01000, 0b00100, 0b00010, 0b00001, 0b00010, 0b00100, 0b01000],
        '_' => [0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b11111],
        '?' => [0b01110, 0b10001, 0b00010, 0b00100, 0b00100, 0b00000, 0b00100],
        '%' => [0b11001, 0b11010, 0b00100, 0b00100, 0b01011, 0b10011, 0b00000],
        '[' => [0b01110, 0b01000, 0b01000, 0b01000, 0b01000, 0b01000, 0b01110],
        ']' => [0b01110, 0b00010, 0b00010, 0b00010, 0b00010, 0b00010, 0b01110],
        '{' => [0b00110, 0b01000, 0b01000, 0b10000, 0b01000, 0b01000, 0b00110],
        '}' => [0b01100, 0b00010, 0b00010, 0b00001, 0b00010, 0b00010, 0b01100],
        ';' => [0b00000, 0b01100, 0b01100, 0b00000, 0b01100, 0b00100, 0b01000],
        '*' => [0b00000, 0b10101, 0b01110, 0b11111, 0b01110, 0b10101, 0b00000],
        _ => [0; 7],
    }
}

fn draw_text(buf: &mut [u8], x: i32, y: i32, text: &str, scale: i32, rgb: [u8; 3]) {
    let mut cx = x;
    for ch in text.chars() {
        let g = glyph_5x7(ch);
        for (row, &bits) in g.iter().enumerate() {
            for col in 0..5 {
                if (bits & (1 << (4 - col))) != 0 {
                    for sy in 0..scale {
                        for sx in 0..scale {
                            set_px(buf, cx + col * scale + sx, y + row as i32 * scale + sy, rgb);
                        }
                    }
                }
            }
        }
        cx += 6 * scale;
    }
}

fn draw_wrapped(buf: &mut [u8], x: i32, mut y: i32, text: &str, max_chars: usize, scale: i32, rgb: [u8; 3]) -> i32 {
    let mut cur = String::new();
    for word in text.split_whitespace() {
        if !cur.is_empty() && cur.len() + 1 + word.len() > max_chars {
            draw_text(buf, x, y, &cur, scale, rgb);
            y += 10 * scale;
            cur.clear();
        }
        if !cur.is_empty() {
            cur.push(' ');
        }
        cur.push_str(word);
    }
    if !cur.is_empty() {
        draw_text(buf, x, y, &cur, scale, rgb);
        y += 10 * scale;
    }
    y
}

fn trunc(s: &str, max_c: usize) -> String {
    // Counted in letters: cutting at a byte stopped the program inside an accent.
    if s.chars().count() <= max_c {
        s.to_string()
    } else {
        s.chars().take(max_c.saturating_sub(2)).chain("..".chars()).collect()
    }
}

/// Render a `1600×900` deterministic visual Logic Proof Sheet PNG.
pub fn render_proof_sheet_png(spec: &LogicSpec, report: &LogicReport) -> Result<Vec<u8>, String> {
    let mut img = vec![0u8; W * H * 3];
    // Obsidian background #0B0F14
    fill_rect(&mut img, 0, 0, W as i32, H as i32, [11, 15, 20]);

    // Subtle dot grid
    for y in (96..H as i32).step_by(32) {
        for x in (24..W as i32).step_by(32) {
            set_px(&mut img, x, y, [22, 31, 44]);
        }
    }

    // Header Bar
    fill_rect(&mut img, 0, 0, W as i32, 86, [16, 22, 31]);
    fill_rect(&mut img, 0, 85, W as i32, 87, [30, 41, 59]);
    draw_text(&mut img, 28, 16, &trunc(&report.title, 48), 3, [226, 232, 240]);
    let sub = format!(
        "CGRM-LOGIC EXACT | KIND {} | SOLVE {:.3}MS | PROOF SHA {}",
        report.kind.to_ascii_uppercase(),
        report.solve_ms,
        &report.proof_sha256[..12]
    );
    draw_text(&mut img, 28, 52, &sub, 2, [148, 163, 184]);

    // Verdict Pill on top right
    let (pill_bg, pill_border, pill_fg) = if report.is_proved {
        ([12, 64, 52], [16, 185, 129], [110, 231, 183])
    } else {
        ([76, 24, 34], [244, 63, 94], [253, 164, 175])
    };
    let v_txt = trunc(&report.verdict, 22);
    let pill_w = (v_txt.len() as i32) * 18 + 38;
    let px0 = W as i32 - 28 - pill_w;
    fill_rect(&mut img, px0, 18, W as i32 - 28, 66, pill_bg);
    stroke_rect(&mut img, px0, 18, W as i32 - 28, 66, pill_border);
    draw_text(&mut img, px0 + 20, 32, &v_txt, 3, pill_fg);

    match &report.outcome {
        LogicOutcome::Prop(p) => {
            // Left card: Problem Statement + Counterexample / Witness Chips
            fill_rect(&mut img, 28, 112, 740, 868, [15, 21, 30]);
            stroke_rect(&mut img, 28, 112, 740, 868, [38, 52, 72]);
            draw_text(&mut img, 52, 134, "FORMAL SPECIFICATION & VERDICT", 2, [56, 189, 248]);
            let mut y = 172;
            y = draw_wrapped(&mut img, 52, y, &p.summary, 52, 2, [226, 232, 240]);
            y += 14;

            if let Some(ref lhs) = spec.lhs {
                draw_text(&mut img, 52, y, "LHS EXPRESSION:", 2, [148, 163, 184]);
                y += 22;
                y = draw_wrapped(&mut img, 64, y, lhs, 50, 2, [125, 211, 252]);
                y += 10;
            }
            if let Some(ref rhs) = spec.rhs {
                draw_text(&mut img, 52, y, "RHS EXPRESSION:", 2, [148, 163, 184]);
                y += 22;
                y = draw_wrapped(&mut img, 64, y, rhs, 50, 2, [251, 191, 36]);
                y += 10;
            }
            if !spec.premises.is_empty() {
                draw_text(&mut img, 52, y, "PREMISES:", 2, [148, 163, 184]);
                y += 22;
                for (i, pr) in spec.premises.iter().take(6).enumerate() {
                    y = draw_wrapped(&mut img, 64, y, &format!("P{}: {}", i + 1, pr), 50, 2, [203, 213, 225]);
                }
                if let Some(ref c) = spec.conclusion {
                    y += 8;
                    draw_text(&mut img, 52, y, "CONCLUSION:", 2, [251, 191, 36]);
                    y += 22;
                    y = draw_wrapped(&mut img, 64, y, c, 50, 2, [253, 224, 71]);
                }
            }
            if let Some(ref f) = spec.formula {
                draw_text(&mut img, 52, y, "FORMULA:", 2, [148, 163, 184]);
                y += 22;
                y = draw_wrapped(&mut img, 64, y, f, 50, 2, [125, 211, 252]);
            }

            // Counterexample / Witness Box
            y = y.max(460);
            fill_rect(&mut img, 50, y, 716, 842, [19, 27, 39]);
            stroke_rect(&mut img, 50, y, 716, 842, pill_border);
            // An answer that was not reached must not be drawn as a proof.
            let undecided = report.status == Status::Undecided;
            let unsat = !p.is_proved && !undecided && p.witness_or_counterexample.is_none();
            let box_title = if undecided {
                "NO ANSWER WITHIN THE LIMIT"
            } else if p.is_proved || unsat {
                "EXACT WITNESS / PROOF SUMMARY"
            } else {
                "EXACT COUNTEREXAMPLE (REFUTATION)"
            };
            draw_text(&mut img, 70, y + 18, box_title, 2, pill_fg);
            let mut cy = y + 52;
            if let Some(ref det) = p.counterexample_detail {
                cy = draw_wrapped(&mut img, 70, cy, det, 48, 2, [253, 224, 71]);
                cy += 10;
            }
            if let Some(ref map) = p.witness_or_counterexample {
                let mut cx = 70;
                for (k, &v) in map {
                    let chip_txt = format!("{} = {}", trunc(k, 14), if v { "TRUE" } else { "FALSE" });
                    let cw = (chip_txt.len() as i32) * 12 + 24;
                    if cx + cw > 700 {
                        cx = 70;
                        cy += 44;
                    }
                    let (cbg, cbd, cfg) = if v {
                        ([12, 62, 50], [16, 185, 129], [167, 243, 208])
                    } else {
                        ([74, 24, 34], [244, 63, 94], [254, 205, 211])
                    };
                    fill_rect(&mut img, cx, cy, cx + cw, cy + 34, cbg);
                    stroke_rect(&mut img, cx, cy, cx + cw, cy + 34, cbd);
                    draw_text(&mut img, cx + 12, cy + 10, &chip_txt, 2, cfg);
                    cx += cw + 12;
                }
            } else {
                let (line, color) = if undecided {
                    ("NOTHING WAS PROVED EITHER WAY.", pill_fg)
                } else if unsat {
                    ("NO ASSIGNMENT MAKES IT TRUE (PROVED).", [110, 231, 183])
                } else {
                    ("ZERO COUNTEREXAMPLES EXIST (100% PROVED)", [110, 231, 183])
                };
                draw_text(&mut img, 70, cy, line, 2, color);
                draw_text(&mut img, 70, cy + 30, &format!("DPLL STEPS: {} | TOTAL STATES: {}", p.dpll_steps, p.total_rows.map_or("OVER 2^63".into(), |n| n.to_string())), 2, [148, 163, 184]);
            }

            // Right card: Color-Coded Truth Table Matrix
            fill_rect(&mut img, 768, 112, 1572, 868, [15, 21, 30]);
            stroke_rect(&mut img, 768, 112, 1572, 868, [38, 52, 72]);
            draw_text(
                &mut img,
                792,
                134,
                &match (p.satisfying_rows, p.total_rows) {
                    (Some(sat), Some(all)) => format!("EXACT TRUTH MATRIX ({sat}/{all} SATISFYING)"),
                    _ => "TRUTH MATRIX NOT SHOWN (OVER 6 VARIABLES)".into(),
                },
                2,
                [56, 189, 248],
            );

            let cols = p.variables.len().min(6);
            let show_lr = p.mode == "equivalent" || p.mode == "entails";
            let total_cols = cols + if show_lr { 3 } else { 1 };
            let col_w = (756 / total_cols.max(1) as i32).max(52);
            let tx0 = 792;
            let ty0 = 172;
            fill_rect(&mut img, tx0, ty0, 1548, ty0 + 34, [24, 34, 48]);
            for (ci, v) in p.variables.iter().take(cols).enumerate() {
                draw_text(&mut img, tx0 + ci as i32 * col_w + 8, ty0 + 10, &trunc(v, 7), 2, [203, 213, 225]);
            }
            if show_lr {
                let l_lbl = if p.mode == "entails" { "PREM" } else { "LHS" };
                let r_lbl = if p.mode == "entails" { "CONC" } else { "RHS" };
                draw_text(&mut img, tx0 + cols as i32 * col_w + 8, ty0 + 10, l_lbl, 2, [125, 211, 252]);
                draw_text(&mut img, tx0 + (cols + 1) as i32 * col_w + 8, ty0 + 10, r_lbl, 2, [251, 191, 36]);
                draw_text(&mut img, tx0 + (cols + 2) as i32 * col_w + 8, ty0 + 10, "OK", 2, [226, 232, 240]);
            } else {
                draw_text(&mut img, tx0 + cols as i32 * col_w + 8, ty0 + 10, "OUT", 2, [226, 232, 240]);
            }

            let max_rows = 19usize;
            let row_h = 33i32;
            for (ri, row) in p.truth_table_preview.iter().take(max_rows).enumerate() {
                let ry = ty0 + 38 + ri as i32 * row_h;
                let row_bg = if !row.result {
                    [58, 22, 32] // highlight falsifying / counterexample row!
                } else if ri % 2 == 0 {
                    [17, 24, 35]
                } else {
                    [14, 19, 28]
                };
                fill_rect(&mut img, tx0, ry, 1548, ry + row_h - 2, row_bg);
                for (ci, v) in p.variables.iter().take(cols).enumerate() {
                    let b = *row.assignment.get(v).unwrap_or(&false);
                    let col = if b { [110, 231, 183] } else { [148, 163, 184] };
                    draw_text(&mut img, tx0 + ci as i32 * col_w + 18, ry + 9, if b { "T" } else { "F" }, 2, col);
                }
                if show_lr {
                    let lv = row.lhs.unwrap_or(false);
                    let rv = row.rhs.unwrap_or(false);
                    draw_text(&mut img, tx0 + cols as i32 * col_w + 18, ry + 9, if lv { "T" } else { "F" }, 2, if lv { [125, 211, 252] } else { [100, 116, 139] });
                    draw_text(&mut img, tx0 + (cols + 1) as i32 * col_w + 18, ry + 9, if rv { "T" } else { "F" }, 2, if rv { [251, 191, 36] } else { [100, 116, 139] });
                    let oc = if row.result { [16, 185, 129] } else { [244, 63, 94] };
                    draw_text(&mut img, tx0 + (cols + 2) as i32 * col_w + 8, ry + 9, if row.result { "YES" } else { "FAIL" }, 2, oc);
                } else {
                    let oc = if row.result { [16, 185, 129] } else { [244, 63, 94] };
                    draw_text(&mut img, tx0 + cols as i32 * col_w + 8, ry + 9, if row.result { "TRUE" } else { "FALSE" }, 2, oc);
                }
            }
        }

        LogicOutcome::Csp(c) => {
            // Left: Solution Assignment Grid; Right: Verified Constraints
            fill_rect(&mut img, 28, 112, 960, 868, [15, 21, 30]);
            stroke_rect(&mut img, 28, 112, 960, 868, [38, 52, 72]);
            draw_text(
                &mut img,
                52,
                134,
                &format!("CSP EXACT ASSIGNMENT MATRIX (SOLUTIONS: {}, NODES: {})", c.solutions_found, c.search_nodes),
                2,
                [56, 189, 248],
            );

            if let Some(ref sol) = c.first_solution {
                let min_v = sol.values().copied().min().unwrap_or(1);
                let max_v = sol.values().copied().max().unwrap_or(5);
                let span = (max_v - min_v + 1).max(1) as i32;
                let gx0 = 260;
                let gw = 660;
                let cell_w = gw / span;

                // Slot headers
                for s in 0..span {
                    let lbl = format!("SLOT {}", min_v + s as i64);
                    draw_text(&mut img, gx0 + s * cell_w + 14, 180, &lbl, 2, [148, 163, 184]);
                }

                let row_h = (620 / sol.len().max(1) as i32).clamp(44, 86);
                for (i, (var, &val)) in sol.iter().enumerate() {
                    let ry = 216 + i as i32 * row_h;
                    draw_text(&mut img, 56, ry + row_h / 2 - 8, &trunc(var, 14), 2, [226, 232, 240]);
                    for s in 0..span {
                        let sx = gx0 + s * cell_w;
                        let active = (min_v + s as i64) == val;
                        let bg = if active { [14, 116, 144] } else { [20, 29, 42] };
                        let bd = if active { [56, 189, 248] } else { [34, 46, 64] };
                        fill_rect(&mut img, sx + 4, ry + 6, sx + cell_w - 4, ry + row_h - 6, bg);
                        stroke_rect(&mut img, sx + 4, ry + 6, sx + cell_w - 4, ry + row_h - 6, bd);
                        if active {
                            draw_text(&mut img, sx + cell_w / 2 - 18, ry + row_h / 2 - 8, &format!("= {val}"), 2, [240, 249, 255]);
                        }
                    }
                }
            } else {
                draw_text(&mut img, 64, 240, "UNSATISFIABLE: NO VALID ASSIGNMENT EXISTS.", 3, [253, 164, 175]);
            }

            // Right: Verified Constraints List
            fill_rect(&mut img, 988, 112, 1572, 868, [15, 21, 30]);
            stroke_rect(&mut img, 988, 112, 1572, 868, [38, 52, 72]);
            draw_text(&mut img, 1012, 134, "CONSTRAINTS CHECKED (ZERO-EVAL)", 2, [251, 191, 36]);
            let mut cy = 180;
            for raw in c.verified_constraints.iter().take(16) {
                let badge = if c.is_proved { "[OK] " } else { "[--] " };
                let col = if c.is_proved { [110, 231, 183] } else { [253, 164, 175] };
                draw_text(&mut img, 1012, cy, &format!("{badge}{}", trunc(raw, 36)), 2, col);
                cy += 38;
            }
        }

        LogicOutcome::Datalog(d) => {
            fill_rect(&mut img, 28, 112, 1572, 868, [15, 21, 30]);
            stroke_rect(&mut img, 28, 112, 1572, 868, [38, 52, 72]);
            draw_text(&mut img, 52, 134, &format!("DATALOG FIXED-POINT PROOF TRACE | QUERY: {}", d.query), 2, [56, 189, 248]);
            draw_text(&mut img, 52, 168, &format!("MATCHES: {}", if d.matches.is_empty() { "NONE".into() } else { d.matches.join(" | ") }), 2, pill_fg);

            let mut cy = 224;
            for (idx, step) in d.proof_trace.iter().take(10).enumerate() {
                fill_rect(&mut img, 52, cy, 1546, cy + 52, [20, 29, 42]);
                stroke_rect(&mut img, 52, cy, 1546, cy + 52, [42, 58, 82]);
                draw_text(&mut img, 70, cy + 8, &format!("STEP {}: DERIVED {}", idx + 1, trunc(&step.fact, 40)), 2, [110, 231, 183]);
                draw_text(&mut img, 70, cy + 30, &format!("FROM: {}  VIA: {}", trunc(&step.from_facts.join(" & "), 45), trunc(&step.via_rule, 48)), 2, [148, 163, 184]);
                cy += 62;
            }
        }

        LogicOutcome::Graph(g) => {
            fill_rect(&mut img, 28, 112, 1572, 868, [15, 21, 30]);
            stroke_rect(&mut img, 28, 112, 1572, 868, [38, 52, 72]);
            draw_text(&mut img, 52, 134, &trunc(&g.summary, 115), 2, pill_fg);

            if let Some(ref gs) = spec.graph {
                let n = gs.nodes.len().max(1);
                let cx = 800.0;
                let cy = 515.0;
                let rad_x = 460.0;
                let rad_y = 260.0;
                let mut coords = Vec::with_capacity(n);
                for i in 0..n {
                    let ang = std::f64::consts::TAU * (i as f64 / n as f64) - std::f64::consts::FRAC_PI_2;
                    coords.push((cx + rad_x * ang.cos(), cy + rad_y * ang.sin()));
                }

                // Highlight edges in shortest path or cycle
                let highlight_pairs = |a: &str, b: &str| -> Option<[u8; 3]> {
                    if let Some(ref cyc) = g.cycle_detected {
                        if cyc.windows(2).any(|w| w[0] == a && w[1] == b) {
                            return Some([244, 63, 94]);
                        }
                    }
                    if let Some(ref sp) = g.shortest_path {
                        if sp.windows(2).any(|w| w[0] == a && w[1] == b) {
                            return Some([56, 189, 248]);
                        }
                    }
                    None
                };

                for e in &gs.edges {
                    let Some(u) = gs.nodes.iter().position(|x| x == &e.from) else { continue };
                    let Some(v) = gs.nodes.iter().position(|x| x == &e.to) else { continue };
                    let (x0, y0) = coords[u];
                    let (x1, y1) = coords[v];
                    let col = highlight_pairs(&e.from, &e.to).unwrap_or([71, 85, 105]);
                    let thick = if highlight_pairs(&e.from, &e.to).is_some() { 3 } else { 1 };
                    draw_line(&mut img, x0, y0, x1, y1, thick, col);
                    // Arrowhead near destination node
                    let dx = x1 - x0;
                    let dy = y1 - y0;
                    let l = dx.hypot(dy).max(1.0);
                    let ux = dx / l;
                    let uy = dy / l;
                    let ax = x1 - ux * 36.0;
                    let ay = y1 - uy * 36.0;
                    draw_line(&mut img, ax, ay, ax - ux * 14.0 - uy * 8.0, ay - uy * 14.0 + ux * 8.0, 2, col);
                    draw_line(&mut img, ax, ay, ax - ux * 14.0 + uy * 8.0, ay - uy * 14.0 - ux * 8.0, 2, col);
                    // Edge weight label
                    let mx = ((x0 + x1) * 0.5) as i32;
                    let my = ((y0 + y1) * 0.5) as i32;
                    draw_text(&mut img, mx + 6, my - 10, &format!("{:.0}", e.weight), 2, [251, 191, 36]);
                }

                for (i, name) in gs.nodes.iter().enumerate() {
                    let (nx, ny) = coords[i];
                    let in_cyc = g.cycle_detected.as_ref().map(|c| c.contains(name)).unwrap_or(false);
                    let in_sp = g.shortest_path.as_ref().map(|p| p.contains(name)).unwrap_or(false);
                    let fill = if in_cyc { [136, 19, 55] } else if in_sp { [14, 116, 144] } else { [30, 41, 59] };
                    let ring = if in_cyc { [244, 63, 94] } else if in_sp { [56, 189, 248] } else { [100, 116, 139] };
                    fill_circle(&mut img, nx as i32, ny as i32, 42, ring);
                    fill_circle(&mut img, nx as i32, ny as i32, 38, fill);
                    let lbl = trunc(name, 6);
                    draw_text(&mut img, nx as i32 - (lbl.len() as i32) * 6, ny as i32 - 7, &lbl, 2, [241, 245, 249]);
                }
            }
        }

        LogicOutcome::Theory(t) => {
            fill_rect(&mut img, 28, 112, 760, 868, [15, 21, 30]);
            stroke_rect(&mut img, 28, 112, 760, 868, [38, 52, 72]);
            draw_text(&mut img, 52, 134, "AXIOMATIC SYSTEM & CONSISTENCY", 2, [56, 189, 248]);
            let mut y = 172;
            y = draw_wrapped(&mut img, 52, y, &t.summary, 54, 2, pill_fg);
            y += 14;
            if let Some(ref ts) = spec.theory {
                draw_text(&mut img, 52, y, "AXIOMS:", 2, [148, 163, 184]);
                y += 24;
                for ax in ts.axioms.iter().take(12) {
                    let in_mus = t.minimal_unsat_core.contains(&ax.id);
                    let is_red = t.redundant_axioms.contains(&ax.id);
                    let col = if in_mus {
                        [253, 164, 175]
                    } else if is_red {
                        [251, 191, 36]
                    } else {
                        [203, 213, 225]
                    };
                    let tag = if in_mus { "[MUS!] " } else if is_red { "[RED] " } else { "[AX]  " };
                    y = draw_wrapped(&mut img, 60, y, &format!("{tag}{}: {}", ax.id, ax.statement), 52, 2, col);
                }
            }

            fill_rect(&mut img, 788, 112, 1572, 868, [15, 21, 30]);
            stroke_rect(&mut img, 788, 112, 1572, 868, [38, 52, 72]);
            draw_text(
                &mut img,
                812,
                134,
                &format!("DEDUCTIVE PROOF CHAIN ({}/{} PROVED)", t.proved_count, t.total_goals),
                2,
                [56, 189, 248],
            );
            let mut cy = 178;
            for st in t.steps.iter().take(10) {
                let ok = st.status == "PROVED";
                let bg = if ok { [14, 42, 42] } else { [58, 22, 32] };
                let bd = if ok { [16, 185, 129] } else { [244, 63, 94] };
                fill_rect(&mut img, 812, cy, 1546, cy + 56, bg);
                stroke_rect(&mut img, 812, cy, 1546, cy + 56, bd);
                draw_text(
                    &mut img,
                    828,
                    cy + 8,
                    &format!("[{}] {} ({}): {}", st.status, st.id, st.role.to_ascii_uppercase(), trunc(&st.statement, 34)),
                    2,
                    if ok { [167, 243, 208] } else { [254, 205, 211] },
                );
                let detail = if let Some(ref cex) = st.counterexample {
                    let pairs: Vec<String> = cex.iter().take(5).map(|(k, v)| format!("{k}={v}")).collect();
                    format!("CEX: {}", pairs.join(", "))
                } else {
                    format!("EXACT PROOF VERIFIED ({} DPLL STEPS)", st.dpll_steps)
                };
                draw_text(&mut img, 828, cy + 32, &trunc(&detail, 56), 2, [203, 213, 225]);
                cy += 66;
            }
        }

        LogicOutcome::Hoare(h) => {
            fill_rect(&mut img, 28, 112, 760, 868, [15, 21, 30]);
            stroke_rect(&mut img, 28, 112, 760, 868, [38, 52, 72]);
            draw_text(&mut img, 52, 134, "HOARE CONTRACT & IMPERATIVE CODE", 2, [56, 189, 248]);
            let mut y = 172;
            y = draw_wrapped(&mut img, 52, y, &h.summary, 54, 2, pill_fg);
            y += 12;
            if let Some(ref hs) = spec.hoare {
                draw_text(&mut img, 52, y, "REQUIRES:", 2, [148, 163, 184]);
                y += 22;
                for r in hs.requires.iter().take(4) {
                    y = draw_wrapped(&mut img, 64, y, r, 52, 2, [125, 211, 252]);
                }
                y += 8;
                draw_text(&mut img, 52, y, "PROGRAM:", 2, [148, 163, 184]);
                y += 22;
                y = draw_wrapped(&mut img, 64, y, &hs.program, 52, 2, [226, 232, 240]);
                y += 8;
                draw_text(&mut img, 52, y, "ENSURES:", 2, [251, 191, 36]);
                y += 22;
                for e in hs.ensures.iter().take(4) {
                    y = draw_wrapped(&mut img, 64, y, e, 52, 2, [253, 224, 71]);
                }
            }

            fill_rect(&mut img, 788, 112, 1572, 868, [15, 21, 30]);
            stroke_rect(&mut img, 788, 112, 1572, 868, [38, 52, 72]);
            draw_text(
                &mut img,
                812,
                134,
                &format!("STATES CHECKED: {} / {} ({})", h.states_checked, h.total_domain_size, if h.exhaustive { "EXHAUSTIVE" } else { "BOUNDED" }),
                2,
                [56, 189, 248],
            );
            if let Some(ref cex) = h.counterexample {
                let mut cy = 180;
                draw_text(&mut img, 812, cy, &format!("FAILURE KIND: {}", cex.kind), 2, [253, 164, 175]);
                cy += 28;
                cy = draw_wrapped(&mut img, 812, cy, &format!("VIOLATED: {}", cex.violated_contract), 56, 2, [253, 224, 71]);
                cy += 14;
                let ins: Vec<String> = cex.inputs.iter().map(|(k, v)| format!("{k}={v}")).collect();
                cy = draw_wrapped(&mut img, 812, cy, &format!("INPUTS: {}", ins.join(", ")), 56, 2, [125, 211, 252]);
                if let Some(rv) = cex.return_value {
                    draw_text(&mut img, 812, cy + 4, &format!("RETURN VALUE: {rv}"), 2, [254, 205, 211]);
                    cy += 28;
                }
                cy += 14;
                draw_text(&mut img, 812, cy, "EXECUTION TRACE:", 2, [148, 163, 184]);
                cy += 24;
                for (i, line) in cex.trace.iter().take(12).enumerate() {
                    draw_text(&mut img, 824, cy, &format!("{:02}. {}", i + 1, trunc(line, 52)), 2, [203, 213, 225]);
                    cy += 24;
                }
            } else {
                let line = match report.status {
                    Status::Yes => "ZERO BUGS FOUND ACROSS CHECKED STATES.",
                    Status::Contradictory => "NO INPUT FITS: NOTHING WAS CHECKED.",
                    _ => "NOT FINISHED: NOTHING WAS PROVED.",
                };
                draw_text(&mut img, 812, 220, line, 3, pill_fg);
            }
        }
    }

    let mut out = Vec::new();
    {
        let mut encoder = png::Encoder::new(BufWriter::new(&mut out), W as u32, H as u32);
        encoder.set_color(png::ColorType::Rgb);
        encoder.set_depth(png::BitDepth::Eight);
        let mut writer = encoder.write_header().map_err(|e| format!("PNG header error: {e}"))?;
        writer.write_image_data(&img).map_err(|e| format!("PNG write error: {e}"))?;
    }
    Ok(out)
}
