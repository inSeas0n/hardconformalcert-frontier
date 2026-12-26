# Security Policy

## Scope & Defensive-Only Verification Posture

`HardConformalCert` is a defensive-only formal verification and cross-language exact-rational parity repository certifying hard coverage constraints and minimax excess prediction-set size bounds in online conformal prediction (`arXiv:2611.22646`) in Pure-`Init` Lean `4.37.0` paired with a zero-dependency Python exact-rational reference engine.

- **Fail-closed hard budget clamping:** Pillar P1 proves that whenever cumulative budget slack satisfies `S_{k-1} + alpha < 1`, any unclamped miscoverage (`e_k = 1`) strictly breaches `S_k >= 0`, so the tracker clamps deterministically to the full label set (`e_k = 0`) with zero pathwise violations.
- **Read-only local telemetry audit:** `scripts/channel1_connectome_hard_conformal_audit.py` operates strictly read-only (disposable `TemporaryDirectory()` SQLite snapshot with `?mode=ro` and `PRAGMA query_only = ON`, `0` mutations to external state, `0 B` GPU) and emits path-redacted receipts.
- **Zero external network calls:** All proofs, golden-vector parity checks, red-team tests, and verification scripts execute deterministically offline (`0` network mutations, `0` exploit or DoS payloads).

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `HardConformalCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
