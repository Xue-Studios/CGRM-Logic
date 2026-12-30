# Security Policy

## Threat Model & Deterministic Sandbox

`CGRM-Logic` is designed to verify untrusted LLM-generated formulas, CSP constraints, Datalog rules, and dependency graphs safely:

- **Zero `eval()` / Zero shell execution:** All logical formulas, arithmetic constraints, Datalog rules, and graph payloads are parsed into bounded ASTs with no filesystem, network, or process access.
- **Resource bounds:** Token length (`<= 4096 B`), AST nesting (`<= 48`), DPLL steps (`<= 250,000`), CSP variables (`<= 24`), CSP backtracking nodes (`<= 300,000`), Datalog fixed-point iterations (`<= 64`, `<= 2,048` facts), and graph nodes (`<= 128`) are strictly bounded to prevent DoS.

## Reporting Security Vulnerabilities

If you discover a security vulnerability, **please do not open a public GitHub issue**. Send a confidential report to:

- **Email:** [security@xuestudios.com](mailto:security@xuestudios.com)
- **Subject:** `[SECURITY DISCLOSURE] - CGRM-Logic - <Brief Description>`

We acknowledge reports within 48 hours and coordinate patches prior to public disclosure.
