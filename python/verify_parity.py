#!/usr/bin/env python3
"""Exact 128/128 Lean-to-Python golden-vector parity verifier for HardConformalCert (`arXiv:2611.22646`).

Reads `artifacts/golden_vectors.json` emitted by `lean/EmitGoldenVectors.lean` and independently
recomputes every rational (`[num, den]`) and boolean output via zero-dependency `python/hard_conformal.py`,
asserting exact 1:1 key-set coverage, `agreement_rate == 1.0`, `pearson_r == 1.0`, and `max_abs_drift == 0.0`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from hard_conformal import (  # noqa: E402
    adaptive_empirical_step,
    channel1_cbf_ville_step,
    hard_clamp_needed,
    hindsight_amgm_metrics,
    next_slack,
    run_hard_trace,
    run_soft_trace,
    size_coverage_envelope,
    trichotomy_metrics,
    uniform_amgm_metrics,
)

EXPECTED_FAMILIES = {
    "p1_hard_budget_trace",
    "p1_clamp_necessity_boundary",
    "p2_size_coverage_finsum",
    "p3_trichotomy_separation",
    "p3_uniform_amgm_frontier",
    "p3_hindsight_amgm_frontier",
    "p4_adaptive_empirical_tracking",
    "p5_channel1_cbf_ville_bridge",
}


def _parse_rat(pair: Any) -> Fraction:
    if not (isinstance(pair, list) and len(pair) == 2 and isinstance(pair[0], int) and isinstance(pair[1], int)):
        raise ValueError(f"Expected [num, den] int pair, got {pair!r}")
    if pair[1] <= 0:
        raise ValueError(f"Non-positive denominator in {pair!r}")
    return Fraction(pair[0], pair[1])


def _rat_pair(q: Fraction) -> list[int]:
    return [q.numerator, q.denominator]


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 2:
        return 1.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 and dy == 0.0:
        return 1.0
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def _evaluate_vector(vec: dict[str, Any]) -> tuple[dict[str, Any], float, float]:
    """Independently compute exact outputs + primary scalar metric pair `(expected, actual)`."""
    fam = vec["family"]
    inp = vec["input"]
    exp = vec["expected"]

    if fam == "p1_hard_budget_trace":
        alpha = _parse_rat(inp["alpha"])
        budget_b = _parse_rat(inp["B"])
        init_k = int(inp["init_k"])
        init_m = _parse_rat(inp["init_M"])
        errs = [bool(x) for x in inp["raw_errors"]]
        hard = run_hard_trace(alpha, budget_b, errs, init_k=init_k, init_m=init_m)
        soft = run_soft_trace(alpha, budget_b, errs, init_k=init_k, init_m=init_m)
        actual = {
            "hard_final_k": hard.k,
            "hard_final_M": _rat_pair(hard.M),
            "hard_final_S": _rat_pair(hard.S),
            "hard_clamps": hard.clamps,
            "hard_violations": hard.violations,
            "hard_budget_ok": hard.S >= 0 and hard.violations == 0,
            "soft_final_S": _rat_pair(soft.S),
            "soft_violations": soft.violations,
            "soft_breached": soft.violations > 0,
        }
        return actual, float(_parse_rat(exp["hard_final_S"])), float(hard.S)

    if fam == "p1_clamp_necessity_boundary":
        s_prev = _parse_rat(inp["S_prev"])
        alpha = _parse_rat(inp["alpha"])
        clamped = hard_clamp_needed(s_prev, alpha)
        s_miss = next_slack(s_prev, alpha, Fraction(1))
        s_safe = next_slack(s_prev, alpha, Fraction(0))
        actual = {
            "clamp_needed": clamped,
            "s_unclamped_miss": _rat_pair(s_miss),
            "s_clamped_safe": _rat_pair(s_safe),
            "unclamped_breaches": s_miss < 0,
        }
        return actual, float(_parse_rat(exp["s_unclamped_miss"])), float(s_miss)

    if fam == "p2_size_coverage_finsum":
        c1 = _parse_rat(inp["c1"])
        c2 = _parse_rat(inp["c2"])
        deltas = [_parse_rat(x) for x in inp["deltas"]]
        excesses = [_parse_rat(x) for x in inp["excesses"]]
        res = size_coverage_envelope(c1, c2, deltas, excesses)
        actual = {
            "cum_delta": _rat_pair(res["cum_delta"]),
            "cum_excess": _rat_pair(res["cum_excess"]),
            "lower_bound": _rat_pair(res["lower_bound"]),
            "upper_bound": _rat_pair(res["upper_bound"]),
            "interval_width": _rat_pair(res["interval_width"]),
            "in_envelope": bool(res["in_envelope"]),
        }
        return actual, float(_parse_rat(exp["cum_excess"])), float(res["cum_excess"])

    if fam == "p3_trichotomy_separation":
        r = _parse_rat(inp["r"])
        res = trichotomy_metrics(r)
        actual = {
            "log_proxy": _rat_pair(res["log_proxy"]),
            "uniform_scale": _rat_pair(res["uniform_scale"]),
            "hindsight_scale": _rat_pair(res["hindsight_scale"]),
            "horizon_T": _rat_pair(res["horizon_T"]),
            "ratio_hind_over_unif": _rat_pair(res["ratio_hind_over_unif"]),
            "strict_trichotomy": bool(res["strict_trichotomy"]),
        }
        return actual, float(_parse_rat(exp["hindsight_scale"])), float(res["hindsight_scale"])

    if fam == "p3_uniform_amgm_frontier":
        res = uniform_amgm_metrics(
            _parse_rat(inp["T"]),
            _parse_rat(inp["v1"]),
            _parse_rat(inp["C"]),
            _parse_rat(inp["delta"]),
        )
        actual = {
            "cost_unif": _rat_pair(res["cost_unif"]),
            "cost_unif_cubed": _rat_pair(res["cost_unif_cubed"]),
            "amgm_rhs": _rat_pair(res["amgm_rhs"]),
            "gap_cubed": _rat_pair(res["gap_cubed"]),
            "is_tight": bool(res["is_tight"]),
            "lower_bound_holds": bool(res["lower_bound_holds"]),
        }
        return actual, float(_parse_rat(exp["cost_unif"])), float(res["cost_unif"])

    if fam == "p3_hindsight_amgm_frontier":
        res = hindsight_amgm_metrics(
            _parse_rat(inp["T"]),
            _parse_rat(inp["v1"]),
            _parse_rat(inp["K"]),
            _parse_rat(inp["delta"]),
        )
        actual = {
            "cost_hind": _rat_pair(res["cost_hind"]),
            "cost_hind_sq": _rat_pair(res["cost_hind_sq"]),
            "amgm_rhs": _rat_pair(res["amgm_rhs"]),
            "gap_sq": _rat_pair(res["gap_sq"]),
            "is_tight": bool(res["is_tight"]),
            "lower_bound_holds": bool(res["lower_bound_holds"]),
        }
        return actual, float(_parse_rat(exp["cost_hind"])), float(res["cost_hind"])

    if fam == "p4_adaptive_empirical_tracking":
        res = adaptive_empirical_step(
            _parse_rat(inp["q_star"]),
            _parse_rat(inp["q_hat"]),
            _parse_rat(inp["eps"]),
            _parse_rat(inp["d_nom"]),
            _parse_rat(inp["c2"]),
            _parse_rat(inp["kappa"]),
            padded=bool(inp["padded"]),
        )
        actual = {
            "d_eff": _rat_pair(res["d_eff"]),
            "threshold": _rat_pair(res["threshold"]),
            "oracle_target": _rat_pair(res["oracle_target"]),
            "dominates_oracle": bool(res["dominates_oracle"]),
            "excess_cost": _rat_pair(res["excess_cost"]),
            "overhead_factor": _rat_pair(res["overhead_factor"]),
            "excess_cap": _rat_pair(res["excess_cap"]),
            "within_cap": bool(res["within_cap"]),
        }
        return actual, float(_parse_rat(exp["threshold"])), float(res["threshold"])

    if fam == "p5_channel1_cbf_ville_bridge":
        res = channel1_cbf_ville_step(
            _parse_rat(inp["alpha"]),
            _parse_rat(inp["B"]),
            int(inp["k"]),
            _parse_rat(inp["M_k"]),
            _parse_rat(inp["h_prev"]),
            _parse_rat(inp["gamma"]),
        )
        actual = {
            "S_k": _rat_pair(res["S_k"]),
            "W_k": _rat_pair(res["W_k"]),
            "cbf_floor": _rat_pair(res["cbf_floor"]),
            "slack_eq_B_minus_W": bool(res["slack_eq_B_minus_W"]),
            "cbf_preserved": bool(res["cbf_preserved"]),
            "ville_safe": bool(res["ville_safe"]),
        }
        return actual, float(_parse_rat(exp["S_k"])), float(res["S_k"])

    raise ValueError(f"Unknown golden vector family: {fam!r}")


def verify_golden_vectors(golden_path: Path) -> dict[str, Any]:
    """Fail-closed verifier asserting exact 1:1 parity across all Lean-emitted golden vectors."""
    raw = golden_path.read_bytes().replace(b"\r\n", b"\n")
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    vectors = data.get("vectors")
    if not isinstance(vectors, list) or len(vectors) == 0:
        raise ValueError("golden_vectors.json missing non-empty 'vectors' list")

    declared_total = int(data.get("total_vectors", -1))
    mismatches: list[dict[str, Any]] = []
    families: dict[str, int] = {}
    seen_ids: set[str] = set()
    exp_scalars: list[float] = []
    act_scalars: list[float] = []
    max_abs_drift = 0.0
    exact_matches = 0

    for vec in vectors:
        vid = str(vec["id"])
        fam = str(vec["family"])
        if vid in seen_ids:
            mismatches.append({"id": vid, "reason": "duplicate_vector_id"})
            continue
        seen_ids.add(vid)
        families[fam] = families.get(fam, 0) + 1

        exp = vec["expected"]
        actual, e_val, a_val = _evaluate_vector(vec)
        exp_scalars.append(e_val)
        act_scalars.append(a_val)
        drift = abs(e_val - a_val)
        if drift > max_abs_drift:
            max_abs_drift = drift

        # Fail-closed exact key-set and exact rational/bool equality
        if set(actual.keys()) != set(exp.keys()) or actual != exp:
            mismatches.append(
                {
                    "id": vid,
                    "family": fam,
                    "expected": exp,
                    "actual": actual,
                }
            )
        else:
            exact_matches += 1

    total = len(vectors)
    agreement_rate = exact_matches / total if total > 0 else 0.0
    pearson = _pearson_r(exp_scalars, act_scalars)
    families_ok = set(families.keys()) == EXPECTED_FAMILIES and all(
        cnt >= 16 for cnt in families.values()
    )
    passed = (
        declared_total == total
        and total >= 128
        and exact_matches == total
        and len(mismatches) == 0
        and max_abs_drift == 0.0
        and abs(pearson - 1.0) <= 1e-12
        and families_ok
    )
    return {
        "schema_version": "hardconformalcert.parity_receipt.v1",
        "pass": passed,
        "golden_vectors_sha256": sha,
        "total_vectors": total,
        "exact_matches": exact_matches,
        "agreement_rate": round(agreement_rate, 12),
        "pearson_r": round(pearson, 12),
        "max_abs_drift": max_abs_drift,
        "families": dict(sorted(families.items())),
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="HardConformalCert Golden-Vector Exact Parity Verifier")
    ap.add_argument(
        "--golden",
        default=str(REPO_ROOT / "artifacts" / "golden_vectors.json"),
        help="Path to Lean-emitted golden_vectors.json",
    )
    ap.add_argument("--write", default="", help="Optional output path for parity receipt JSON")
    ap.add_argument("--strict", action="store_true")
    args = ap.parse_args(argv)

    res = verify_golden_vectors(Path(args.golden))
    payload = json.dumps(res, indent=2) + "\n"
    if args.write:
        out = Path(args.write)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if res["pass"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
