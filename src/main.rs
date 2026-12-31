//! CGRM-Logic CLI — Deterministic SAT/Equivalence, CSP, Datalog, Graph & Proof Sheet Renderer.

use std::fs;
use std::io::Read;
use std::path::PathBuf;

use cgrm_logic::{
    list_presets, preset_spec, render_proof_sheet_png, solve_logic, LogicSpec,
    LLM_LOGIC_SYSTEM_PROMPT,
};

fn usage() {
    eprintln!(
        "cgrm-logic v0.2.0 — Deterministic Formal Logic, SAT, CSP, Datalog, Graph, Theory & Hoare Verifier\n\
         \n\
         USAGE:\n\
           cgrm-logic preset <name> [--png out.png] [--json-out spec.json]\n\
           cgrm-logic solve (--in spec.json | --stdin) [--png out.png]\n\
           cgrm-logic list-presets\n\
           cgrm-logic spec\n"
    );
}

fn write_with_dirs(path: &PathBuf, bytes: &[u8]) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
    }
    fs::write(path, bytes).map_err(|e| e.to_string())
}

fn run_spec(spec: &LogicSpec, png_path: Option<PathBuf>) {
    let report = match solve_logic(spec) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("Solve error: {e}");
            std::process::exit(1);
        }
    };
    if let Some(ref pp) = png_path {
        match render_proof_sheet_png(spec, &report) {
            Ok(bytes) => {
                if let Err(e) = write_with_dirs(pp, &bytes) {
                    eprintln!("Failed writing PNG '{}': {e}", pp.display());
                    std::process::exit(1);
                }
            }
            Err(e) => {
                eprintln!("PNG render error: {e}");
                std::process::exit(1);
            }
        }
    }
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        usage();
        return;
    }

    match args[0].as_str() {
        "list-presets" => {
            for p in list_presets() {
                println!("{p}");
            }
        }
        "spec" => {
            println!("{LLM_LOGIC_SYSTEM_PROMPT}");
        }
        "preset" => {
            if args.len() < 2 {
                eprintln!("Missing preset name.");
                std::process::exit(1);
            }
            let name = &args[1];
            let mut png_path = None;
            let mut json_out = None;
            let mut i = 2usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--png" if i + 1 < args.len() => { png_path = Some(PathBuf::from(&args[i + 1])); i += 2; }
                    "--json-out" if i + 1 < args.len() => { json_out = Some(PathBuf::from(&args[i + 1])); i += 2; }
                    other => { eprintln!("Unknown flag: {other}"); std::process::exit(1); }
                }
            }
            let spec = match preset_spec(name) {
                Ok(s) => s,
                Err(e) => { eprintln!("Error: {e}"); std::process::exit(1); }
            };
            if let Some(ref jp) = json_out {
                let pretty = serde_json::to_string_pretty(&spec).unwrap();
                if let Err(e) = write_with_dirs(jp, pretty.as_bytes()) {
                    eprintln!("Failed writing JSON: {e}");
                    std::process::exit(1);
                }
            }
            run_spec(&spec, png_path);
        }
        "solve" => {
            let mut in_path = None;
            let mut use_stdin = false;
            let mut png_path = None;
            let mut i = 1usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--in" if i + 1 < args.len() => { in_path = Some(PathBuf::from(&args[i + 1])); i += 2; }
                    "--stdin" => { use_stdin = true; i += 1; }
                    "--png" if i + 1 < args.len() => { png_path = Some(PathBuf::from(&args[i + 1])); i += 2; }
                    other => { eprintln!("Unknown flag: {other}"); std::process::exit(1); }
                }
            }
            let raw = if use_stdin {
                let mut s = String::new();
                if let Err(e) = std::io::stdin().read_to_string(&mut s) {
                    eprintln!("Failed reading stdin: {e}");
                    std::process::exit(1);
                }
                s
            } else if let Some(ref p) = in_path {
                match fs::read_to_string(p) {
                    Ok(s) => s,
                    Err(e) => { eprintln!("Failed reading '{}': {e}", p.display()); std::process::exit(1); }
                }
            } else {
                eprintln!("Provide either --in <spec.json> or --stdin.");
                std::process::exit(1);
            };
            let spec: LogicSpec = match serde_json::from_str(&raw) {
                Ok(s) => s,
                Err(e) => { eprintln!("Invalid LogicSpec JSON: {e}"); std::process::exit(1); }
            };
            run_spec(&spec, png_path);
        }
        other => {
            eprintln!("Unknown subcommand '{other}'.");
            usage();
            std::process::exit(1);
        }
    }
}
