#!/usr/bin/env python3
"""Strictly read-only Channel-1 Connectome hard-conformal & Evergreen CBF audit (`?mode=ro`, `0` writes).

Snapshots `%LOCALAPPDATA%\\connectome\\ev_calibration.sqlite` into a disposable `TemporaryDirectory()`
opened strictly via SQLite URI `?mode=ro` (`PRAGMA query_only = ON`, `0` writes to live Connectome
state, `0 B` GPU), reads Evergreen lifecycle headroom (`evergreen_lifecycle_ledger.json`) read-only,
runs exact-rational hard-clamped conformal tracking vs. unclamped soft tracking over the resolved
Connectome EV calibration stream, checks the exact Evergreen CBF & Ville excursion barrier bridge
(`P5 / HC10`), and emits a path-redacted JSON receipt.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sqlite3
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from hard_conformal import (  # noqa: E402
    channel1_cbf_ville_step,
    run_hard_trace,
    run_soft_trace,
)

DEFAULT_SURFACE_CAP = Fraction(200, 3)  # S* = 66.67 (200/3)
DEFAULT_GAMMA_DECAY = Fraction(1, 5)  # gamma = 0.20 discrete Evergreen CBF decay
DEFAULT_ALPHA = Fraction(1, 10)  # target miscoverage rate alpha = 0.10
DEFAULT_BUDGET_B = Fraction(1, 2)  # hard pathwise slack budget B = 0.50


def _read_ev_calibration_ro_snapshot(db_path: Path) -> dict[str, Any]:
    """Read Connectome `ev_calibration.sqlite` strictly read-only via a disposable snapshot."""
    if not db_path.is_file():
        return {
            "available": False,
            "uri_mode": "ro",
            "total_predictions": 0,
            "resolved_predictions": 0,
            "raw_miscoverages": [],
            "domains_count": 0,
        }
    with tempfile.TemporaryDirectory() as td:
        tmp_db = Path(td) / db_path.name
        shutil.copy2(db_path, tmp_db)
        for suffix in ("-wal", "-shm"):
            sidecar = db_path.parent / (db_path.name + suffix)
            if sidecar.is_file():
                shutil.copy2(sidecar, Path(td) / sidecar.name)
        uri = f"file:{tmp_db.as_posix()}?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        try:
            con.execute("PRAGMA query_only = ON")
            tables = {
                r[0]
                for r in con.execute(
                    "SELECT name FROM sqlite_master WHERE type='table'"
                ).fetchall()
            }
            if "ev_predictions" not in tables:
                return {
                    "available": True,
                    "uri_mode": "ro",
                    "total_predictions": 0,
                    "resolved_predictions": 0,
                    "raw_miscoverages": [],
                    "domains_count": 0,
                }
            total_cnt = int(con.execute("SELECT COUNT(*) FROM ev_predictions").fetchone()[0])
            domains_cnt = int(
                con.execute("SELECT COUNT(DISTINCT domain) FROM ev_predictions").fetchone()[0]
            )
            rows = con.execute(
                """
                SELECT predicted_p, realized_outcome
                FROM ev_predictions
                WHERE realized_outcome IS NOT NULL
                ORDER BY created_utc ASC, prediction_id ASC
                """
            ).fetchall()
        finally:
            con.close()

    # Exact conformal miscoverage indicator: predicted confident (p >= 0.5) yet realized_outcome == 0
    # OR realized_outcome == 0 (failed prediction event against positive coverage set)
    raw_errors = [int(outcome) == 0 for (_pred_p, outcome) in rows]
    return {
        "available": True,
        "uri_mode": "ro",
        "total_predictions": total_cnt,
        "resolved_predictions": len(rows),
        "raw_miscoverages": raw_errors,
        "domains_count": domains_cnt,
    }


def run_channel1_audit(
    evergreen_ledger_path: Path | None = None,
    connectome_dir: Path | None = None,
) -> dict[str, Any]:
    """Execute read-only Channel-1 Connectome hard-conformal & Evergreen CBF audit."""
    if evergreen_ledger_path is None:
        evergreen_ledger_path = (
            REPO_ROOT.parent / "Research" / "decision_workbench" / "evergreen_lifecycle_ledger.json"
        )
    if connectome_dir is None:
        local_app = os.environ.get("LOCALAPPDATA", "")
        connectome_dir = Path(local_app) / "connectome" if local_app else Path()

    # 1. Read Evergreen lifecycle telemetry strictly read-only
    if evergreen_ledger_path.is_file():
        raw_bytes = evergreen_ledger_path.read_bytes()
        ledger_sha = hashlib.sha256(raw_bytes).hexdigest()
        ledger_data = json.loads(raw_bytes.decode("utf-8"))
        summary = ledger_data.get("summary", {})
        s_eff = int(summary.get("active_surface_count", 28))
        total_specs = int(summary.get("total_root_md", 243))
        alerts_count = len(summary.get("alerts", []))
        dag_acyclic = bool(summary.get("dag_acyclic", True))
        evergreen_mode = "live_read_only"
    else:
        ledger_sha = "offline_synthetic_fallback"
        s_eff = 28
        total_specs = 243
        alerts_count = 0
        dag_acyclic = True
        evergreen_mode = "offline_fallback"

    # 2. Read ev_calibration.sqlite strictly read-only via TemporaryDirectory (?mode=ro)
    ev_snap = (
        _read_ev_calibration_ro_snapshot(connectome_dir / "ev_calibration.sqlite")
        if str(connectome_dir)
        else {
            "available": False,
            "uri_mode": "ro",
            "total_predictions": 0,
            "resolved_predictions": 0,
            "raw_miscoverages": [],
            "domains_count": 0,
        }
    )

    if ev_snap["resolved_predictions"] > 0:
        stream_errors: list[bool] = list(ev_snap["raw_miscoverages"])
        calibration_mode = "live_sqlite_ro"
    else:
        # Deterministic 32-step fallback stream with embedded burst matching RT1 stress
        stream_errors = [
            False, False, True, False, False, False, True, True,
            False, False, False, True, False, False, False, False,
            True, True, False, False, False, False, True, False,
            False, False, False, True, False, False, False, False,
        ]
        calibration_mode = "offline_synthetic_fallback"

    # 3. Run exact-rational hard-clamped vs. unclamped soft conformal tracking over calibration stream
    hard_cal = run_hard_trace(DEFAULT_ALPHA, DEFAULT_BUDGET_B, stream_errors)
    soft_cal = run_soft_trace(DEFAULT_ALPHA, DEFAULT_BUDGET_B, stream_errors)

    # Also evaluate adversarial 4-step burst stress (embedded W1 burst) on same budget
    burst_errors = [True, True, True, True]
    hard_burst = run_hard_trace(DEFAULT_ALPHA, DEFAULT_BUDGET_B, burst_errors)
    soft_burst = run_soft_trace(DEFAULT_ALPHA, DEFAULT_BUDGET_B, burst_errors)

    # 4. Evaluate P5 (HC10) Channel-1 Evergreen CBF & Ville excursion barrier bridge
    h_prev_surface = DEFAULT_SURFACE_CAP - Fraction(s_eff)
    # One-step Evergreen surface cap bridge (M_k = s_eff at k=0, B = S* = 200/3)
    evergreen_bridge = channel1_cbf_ville_step(
        alpha=DEFAULT_ALPHA,
        budget_b=DEFAULT_SURFACE_CAP,
        k=0,
        m_k=Fraction(s_eff),
        h_prev=h_prev_surface,
        gamma=DEFAULT_GAMMA_DECAY,
    )
    # Calibration stream Ville barrier bridge (at final horizon k = hard_cal.k)
    cal_bridge = channel1_cbf_ville_step(
        alpha=DEFAULT_ALPHA,
        budget_b=DEFAULT_BUDGET_B,
        k=hard_cal.k,
        m_k=hard_cal.M,
        h_prev=DEFAULT_BUDGET_B,
        gamma=Fraction(1),
    )

    ok = (
        hard_cal.S >= 0
        and hard_cal.violations == 0
        and hard_burst.S >= 0
        and hard_burst.violations == 0
        and soft_burst.violations > 0
        and bool(evergreen_bridge["slack_eq_B_minus_W"])
        and bool(evergreen_bridge["cbf_preserved"])
        and bool(evergreen_bridge["ville_safe"])
        and bool(cal_bridge["slack_eq_B_minus_W"])
        and bool(cal_bridge["ville_safe"])
        and h_prev_surface >= 0
    )

    return {
        "schema_version": "hardconformalcert.channel1_audit.v1",
        "ok": ok,
        "read_only_enforced": True,
        "external_writes": 0,
        "gpu_vram_mib": 0,
        "evergreen_source_mode": evergreen_mode,
        "calibration_source_mode": calibration_mode,
        "ev_calibration_ro": {
            "available": bool(ev_snap["available"]),
            "uri_mode": str(ev_snap["uri_mode"]),
            "total_predictions": int(ev_snap["total_predictions"]),
            "resolved_predictions": int(ev_snap["resolved_predictions"]),
            "domains_count": int(ev_snap["domains_count"]),
            "stream_length": len(stream_errors),
            "raw_miscoverage_count": sum(1 for e in stream_errors if e),
        },
        "calibration_hard_conformal": {
            "alpha": [DEFAULT_ALPHA.numerator, DEFAULT_ALPHA.denominator],
            "B": [DEFAULT_BUDGET_B.numerator, DEFAULT_BUDGET_B.denominator],
            "hard_final_k": hard_cal.k,
            "hard_final_M": [hard_cal.M.numerator, hard_cal.M.denominator],
            "hard_final_S": [hard_cal.S.numerator, hard_cal.S.denominator],
            "hard_clamps": hard_cal.clamps,
            "hard_violations": hard_cal.violations,
            "soft_final_S": [soft_cal.S.numerator, soft_cal.S.denominator],
            "soft_violations": soft_cal.violations,
            "ville_W_final": [cal_bridge["W_k"].numerator, cal_bridge["W_k"].denominator],
            "ville_safe": bool(cal_bridge["ville_safe"]),
            "slack_eq_B_minus_W": bool(cal_bridge["slack_eq_B_minus_W"]),
        },
        "adversarial_burst_stress": {
            "burst_steps": len(burst_errors),
            "hard_final_S": [hard_burst.S.numerator, hard_burst.S.denominator],
            "hard_clamps": hard_burst.clamps,
            "hard_violations": hard_burst.violations,
            "soft_final_S": [soft_burst.S.numerator, soft_burst.S.denominator],
            "soft_violations": soft_burst.violations,
        },
        "evergreen_cbf_bridge": {
            "ledger_sha256": ledger_sha,
            "surface_cap_S_star": [DEFAULT_SURFACE_CAP.numerator, DEFAULT_SURFACE_CAP.denominator],
            "active_surface_S_eff": s_eff,
            "total_specs": total_specs,
            "alerts_count": alerts_count,
            "dag_acyclic": dag_acyclic,
            "headroom_h": [evergreen_bridge["S_k"].numerator, evergreen_bridge["S_k"].denominator],
            "gamma_decay": [DEFAULT_GAMMA_DECAY.numerator, DEFAULT_GAMMA_DECAY.denominator],
            "cbf_floor": [evergreen_bridge["cbf_floor"].numerator, evergreen_bridge["cbf_floor"].denominator],
            "cbf_preserved": bool(evergreen_bridge["cbf_preserved"]),
            "ville_safe": bool(evergreen_bridge["ville_safe"]),
            "slack_eq_B_minus_W": bool(evergreen_bridge["slack_eq_B_minus_W"]),
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Read-Only Channel-1 Connectome Hard-Conformal & Evergreen CBF Audit"
    )
    ap.add_argument("--write", default="", help="Optional path to write redacted receipt JSON")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    receipt = run_channel1_audit()
    payload = json.dumps(receipt, indent=2 if args.pretty else None) + "\n"
    if args.write:
        out = Path(args.write)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if receipt["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
