#!/usr/bin/env python3
"""Zero-dependency exact-rational (`fractions.Fraction`) online conformal prediction engine
for HardConformalCert (`arXiv:2611.22646`).

Implements Pillars P1–P5 with zero floating-point drift on exact rational trajectories:
- P1: Hard pathwise coverage budget envelope (`S_k = alpha*k + B - M_k >= 0`) and fail-closed
      full-set clamping (`S_{k-1} + alpha < 1 => e_k = 0`) vs. unclamped soft tracker.
- P2: Regularity size-coverage coupling (`Delta_t in [c1*delta_t, c2*delta_t]`) and cumulative
      `FinSum` bracketing.
- P3: Three-regime minimax excess-cost trichotomy (`Theta(log T) << Theta(T^{1/3}) << Theta(sqrt(T))`),
      exact algebraic separation `6(r-1) < r^2 < r^3` (`T = r^6`), rational 3-term & 2-term AM-GM
      minimax lower bounds, and exact rational regime schedules.
- P4: Distribution-free adaptive empirical-quantile tracking with confidence padding
      `d_eff = d_nom + eps` guaranteeing oracle domination (`q_hat + d_eff >= q_star + d_nom`)
      and bounded excess `<= c2 * (1 + 2*kappa) * d_nom` without prior distribution knowledge.
- P5: Channel-1 Connectome Evergreen CBF & Ville excursion martingale bridge
      (`S_k = B - W_k >= 0 <=> W_k = M_k - alpha*k <= B` and `h_k >= (1 - gamma) * h_{k-1} >= 0`).
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from enum import StrEnum
from fractions import Fraction
from typing import Any


class ConformalRegime(StrEnum):
    FIXED_HORIZON = "fixed_horizon"
    UNIFORM_OVER_K = "uniform_over_k"
    HINDSIGHT_WORST_CASE = "hindsight_worst_case"


@dataclass(frozen=True)
class BudgetState:
    k: int
    M: Fraction
    S: Fraction
    clamps: int
    violations: int


@dataclass(frozen=True)
class TraceStepRecord:
    k: int
    raw_err: bool
    clamped: bool
    effective_err: int
    M: Fraction
    S: Fraction
    W: Fraction
    delta: Fraction
    excess: Fraction


@dataclass(frozen=True)
class TraceResult:
    final_state: BudgetState
    steps: tuple[TraceStepRecord, ...]
    total_delta: Fraction
    total_excess: Fraction
    max_ville_excursion: Fraction
    min_slack: Fraction


def _require_fraction(x: Fraction | int, name: str) -> Fraction:
    if isinstance(x, bool):
        raise TypeError(f"{name} must be Fraction or int, not bool")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"{name} must be Fraction or int, got {type(x).__name__}")


def hard_clamp_needed(s_prev: Fraction, alpha: Fraction) -> bool:
    """P1 (HC02): True iff `S_{k-1} + alpha < 1`, forcing a full-set clamp (`e_k = 0`)."""
    s_prev = _require_fraction(s_prev, "s_prev")
    alpha = _require_fraction(alpha, "alpha")
    return (s_prev + alpha) < Fraction(1)


def next_slack(s_prev: Fraction, alpha: Fraction, e_k: Fraction) -> Fraction:
    """Exact single-step slack recurrence `S_k = S_{k-1} + alpha - e_k`."""
    return _require_fraction(s_prev, "s_prev") + _require_fraction(alpha, "alpha") - _require_fraction(e_k, "e_k")


def hard_step(alpha: Fraction, state: BudgetState, raw_err: bool) -> BudgetState:
    """Single hard-clamped conformal step preserving `S_k >= 0` pathwise."""
    alpha = _require_fraction(alpha, "alpha")
    if hard_clamp_needed(state.S, alpha):
        s_next = next_slack(state.S, alpha, Fraction(0))
        return BudgetState(
            k=state.k + 1,
            M=state.M,
            S=s_next,
            clamps=state.clamps + 1,
            violations=state.violations,
        )
    e_k = Fraction(1) if raw_err else Fraction(0)
    s_next = next_slack(state.S, alpha, e_k)
    v_next = state.violations + (1 if s_next < 0 else 0)
    return BudgetState(
        k=state.k + 1,
        M=state.M + e_k,
        S=s_next,
        clamps=state.clamps,
        violations=v_next,
    )


def soft_step(alpha: Fraction, state: BudgetState, raw_err: bool) -> BudgetState:
    """Single unclamped soft conformal step (may violate `S_k >= 0`)."""
    alpha = _require_fraction(alpha, "alpha")
    e_k = Fraction(1) if raw_err else Fraction(0)
    s_next = next_slack(state.S, alpha, e_k)
    v_next = state.violations + (1 if s_next < 0 else 0)
    return BudgetState(
        k=state.k + 1,
        M=state.M + e_k,
        S=s_next,
        clamps=state.clamps,
        violations=v_next,
    )


def run_hard_trace(
    alpha: Fraction,
    budget_b: Fraction,
    raw_errors: Sequence[bool],
    *,
    init_k: int = 0,
    init_m: Fraction = Fraction(0),
) -> BudgetState:
    """Run hard-clamped tracker over a binary miscoverage stream."""
    alpha = _require_fraction(alpha, "alpha")
    budget_b = _require_fraction(budget_b, "budget_b")
    init_m = _require_fraction(init_m, "init_m")
    if not (Fraction(0) < alpha < Fraction(1)):
        raise ValueError("alpha must satisfy 0 < alpha < 1")
    if budget_b < 0:
        raise ValueError("budget_b must be >= 0")
    s0 = alpha * init_k + budget_b - init_m
    st = BudgetState(k=init_k, M=init_m, S=s0, clamps=0, violations=0)
    for err in raw_errors:
        st = hard_step(alpha, st, bool(err))
    return st


def run_soft_trace(
    alpha: Fraction,
    budget_b: Fraction,
    raw_errors: Sequence[bool],
    *,
    init_k: int = 0,
    init_m: Fraction = Fraction(0),
) -> BudgetState:
    """Run unclamped soft tracker over a binary miscoverage stream."""
    alpha = _require_fraction(alpha, "alpha")
    budget_b = _require_fraction(budget_b, "budget_b")
    init_m = _require_fraction(init_m, "init_m")
    s0 = alpha * init_k + budget_b - init_m
    st = BudgetState(k=init_k, M=init_m, S=s0, clamps=0, violations=0)
    for err in raw_errors:
        st = soft_step(alpha, st, bool(err))
    return st


def size_coverage_envelope(
    c1: Fraction,
    c2: Fraction,
    deltas: Sequence[Fraction],
    excesses: Sequence[Fraction],
) -> dict[str, Any]:
    """P2 (HC03-HC04): Evaluate cumulative FinSum size-coverage bracketing."""
    c1 = _require_fraction(c1, "c1")
    c2 = _require_fraction(c2, "c2")
    if len(deltas) != len(excesses):
        raise ValueError("deltas and excesses must have equal length")
    if not (Fraction(0) < c1 <= c2):
        raise ValueError("regularity constants must satisfy 0 < c1 <= c2")
    d_list = [_require_fraction(x, "delta") for x in deltas]
    e_list = [_require_fraction(x, "excess") for x in excesses]
    cum_delta = sum(d_list, Fraction(0))
    cum_excess = sum(e_list, Fraction(0))
    lower_bound = c1 * cum_delta
    upper_bound = c2 * cum_delta
    pointwise_ok = all(c1 * d <= ex <= c2 * d for d, ex in zip(d_list, e_list, strict=True))
    in_envelope = lower_bound <= cum_excess <= upper_bound
    return {
        "cum_delta": cum_delta,
        "cum_excess": cum_excess,
        "lower_bound": lower_bound,
        "upper_bound": upper_bound,
        "interval_width": upper_bound - lower_bound,
        "pointwise_ok": pointwise_ok,
        "in_envelope": in_envelope,
    }


def trichotomy_metrics(r: Fraction) -> dict[str, Any]:
    """P3 (HC05-HC06): Exact rational 3-regime trichotomy metrics at `T = r^6`."""
    r = _require_fraction(r, "r")
    if r <= 0:
        raise ValueError("r must be strictly positive")
    log_proxy = Fraction(6) * (r - Fraction(1))
    uniform_scale = r * r
    hindsight_scale = r * r * r
    horizon_t = hindsight_scale * hindsight_scale
    ratio = hindsight_scale / uniform_scale
    strict_trichotomy = (Fraction(0) < log_proxy < uniform_scale < hindsight_scale)
    return {
        "r": r,
        "log_proxy": log_proxy,
        "uniform_scale": uniform_scale,
        "hindsight_scale": hindsight_scale,
        "horizon_T": horizon_t,
        "ratio_hind_over_unif": ratio,
        "strict_trichotomy": strict_trichotomy,
    }


def uniform_amgm_metrics(
    horizon_t: Fraction,
    v1: Fraction,
    c_const: Fraction,
    delta: Fraction,
) -> dict[str, Any]:
    """P3 (HC07): Exact rational 3-term AM-GM uniform-regime tradeoff evaluation."""
    t_q = _require_fraction(horizon_t, "horizon_t")
    v1_q = _require_fraction(v1, "v1")
    c_q = _require_fraction(c_const, "c_const")
    d_q = _require_fraction(delta, "delta")
    if not (t_q > 0 and v1_q > 0 and c_q > 0 and d_q > 0):
        raise ValueError("T, v1, C, delta must all be strictly positive")
    cost = t_q * v1_q * d_q + c_q / (t_q * d_q * d_q)
    cost_cubed = cost * cost * cost
    amgm_rhs = Fraction(27, 4) * v1_q * v1_q * c_q * t_q
    gap_cubed = cost_cubed - amgm_rhs
    return {
        "cost_unif": cost,
        "cost_unif_cubed": cost_cubed,
        "amgm_rhs": amgm_rhs,
        "gap_cubed": gap_cubed,
        "is_tight": gap_cubed == 0,
        "lower_bound_holds": cost_cubed >= amgm_rhs,
    }


def hindsight_amgm_metrics(
    horizon_t: Fraction,
    v1: Fraction,
    k_const: Fraction,
    delta: Fraction,
) -> dict[str, Any]:
    """P3 (HC08): Exact rational 2-term AM-GM hindsight-regime tradeoff evaluation."""
    t_q = _require_fraction(horizon_t, "horizon_t")
    v1_q = _require_fraction(v1, "v1")
    k_q = _require_fraction(k_const, "k_const")
    d_q = _require_fraction(delta, "delta")
    if not (t_q > 0 and v1_q > 0 and k_q > 0 and d_q > 0):
        raise ValueError("T, v1, K, delta must all be strictly positive")
    cost = t_q * v1_q * d_q + k_q / d_q
    cost_sq = cost * cost
    amgm_rhs = Fraction(4) * v1_q * k_q * t_q
    gap_sq = cost_sq - amgm_rhs
    return {
        "cost_hind": cost,
        "cost_hind_sq": cost_sq,
        "amgm_rhs": amgm_rhs,
        "gap_sq": gap_sq,
        "is_tight": gap_sq == 0,
        "lower_bound_holds": cost_sq >= amgm_rhs,
    }


def adaptive_empirical_step(
    q_star: Fraction,
    q_hat: Fraction,
    eps: Fraction,
    d_nom: Fraction,
    c2: Fraction,
    kappa: Fraction,
    *,
    padded: bool = True,
) -> dict[str, Any]:
    """P4 (HC09): Distribution-free adaptive empirical quantile step without score-law knowledge."""
    q_star = _require_fraction(q_star, "q_star")
    q_hat = _require_fraction(q_hat, "q_hat")
    eps = _require_fraction(eps, "eps")
    d_nom = _require_fraction(d_nom, "d_nom")
    c2 = _require_fraction(c2, "c2")
    kappa = _require_fraction(kappa, "kappa")
    if eps < 0 or d_nom <= 0 or c2 <= 0 or kappa < 0:
        raise ValueError("Invalid domain for adaptive empirical step")
    d_eff = d_nom + eps if padded else d_nom
    threshold = q_hat + d_eff
    oracle_target = q_star + d_nom
    dominates_oracle = threshold >= oracle_target
    excess_cost = c2 * (threshold - q_star)
    overhead_factor = Fraction(1) + Fraction(2) * kappa
    excess_cap = c2 * overhead_factor * d_nom
    within_cap = excess_cost <= excess_cap
    return {
        "d_eff": d_eff,
        "threshold": threshold,
        "oracle_target": oracle_target,
        "dominates_oracle": dominates_oracle,
        "excess_cost": excess_cost,
        "overhead_factor": overhead_factor,
        "excess_cap": excess_cap,
        "within_cap": within_cap,
    }


def channel1_cbf_ville_step(
    alpha: Fraction,
    budget_b: Fraction,
    k: int,
    m_k: Fraction,
    h_prev: Fraction,
    gamma: Fraction,
) -> dict[str, Any]:
    """P5 (HC10): Channel-1 Connectome Evergreen CBF & Ville excursion barrier evaluation."""
    alpha = _require_fraction(alpha, "alpha")
    budget_b = _require_fraction(budget_b, "budget_b")
    m_k = _require_fraction(m_k, "m_k")
    h_prev = _require_fraction(h_prev, "h_prev")
    gamma = _require_fraction(gamma, "gamma")
    if not (Fraction(0) < gamma <= Fraction(1)):
        raise ValueError("gamma must satisfy 0 < gamma <= 1")
    s_k = alpha * k + budget_b - m_k
    w_k = m_k - alpha * k
    cbf_floor = (Fraction(1) - gamma) * h_prev
    slack_eq = s_k == (budget_b - w_k)
    cbf_preserved = (h_prev >= 0) and (s_k >= cbf_floor) and (s_k >= 0)
    ville_safe = w_k <= budget_b
    return {
        "S_k": s_k,
        "W_k": w_k,
        "cbf_floor": cbf_floor,
        "slack_eq_B_minus_W": slack_eq,
        "cbf_preserved": cbf_preserved,
        "ville_safe": ville_safe,
    }


def schedule_inflation(regime: ConformalRegime, r: int, t: int, *, base_scale: Fraction = Fraction(1)) -> Fraction:
    """Exact rational quantile-inflation schedule across the 3 minimax regimes at horizon `T = r^6`.

    - `FIXED_HORIZON`: `delta_t = base_scale * 6*(r-1) / T` (cumulative `Theta(log T)`)
    - `UNIFORM_OVER_K`: `delta_t = base_scale / r^4` (cumulative `T * delta = r^2 = T^{1/3}`)
    - `HINDSIGHT_WORST_CASE`: `delta_t = base_scale / r^3` (cumulative `T * delta = r^3 = sqrt(T)`)
    """
    if r < 2 or t < 1:
        raise ValueError("r >= 2 and t >= 1 required")
    horizon_t = r ** 6
    if regime == ConformalRegime.FIXED_HORIZON:
        return base_scale * Fraction(6 * (r - 1), horizon_t)
    if regime == ConformalRegime.UNIFORM_OVER_K:
        return base_scale * Fraction(1, r ** 4)
    if regime == ConformalRegime.HINDSIGHT_WORST_CASE:
        return base_scale * Fraction(1, r ** 3)
    raise ValueError(f"Unknown regime: {regime}")


def empirical_upper_quantile(scores: Sequence[Fraction], level: Fraction) -> Fraction:
    """Distribution-free exact finite-sample empirical quantile from past nonconformity scores."""
    if not scores:
        return Fraction(0)
    if not (Fraction(0) <= level <= Fraction(1)):
        raise ValueError("level must be in [0, 1]")
    ordered = sorted(_require_fraction(s, "score") for s in scores)
    n = len(ordered)
    # Exact ceil(level * n) without floating-point rounding
    num = level.numerator * n
    den = level.denominator
    idx_1based = (num + den - 1) // den
    idx = max(0, min(n - 1, idx_1based - 1))
    return ordered[idx]


def run_adaptive_hard_conformal(
    scores: Sequence[Fraction],
    alpha: Fraction,
    budget_b: Fraction,
    d_nom_schedule: Sequence[Fraction],
    eps_schedule: Sequence[Fraction],
    *,
    c1: Fraction = Fraction(1),
    c2: Fraction = Fraction(2),
    clamp_penalty_size: Fraction = Fraction(1),
) -> TraceResult:
    """Run distribution-free adaptive hard-clamped online conformal prediction over a score stream.

    At each step `t >= 1`:
    - Forms empirical `(1 - alpha)` quantile `q_hat_t` from past scores `scores[:t-1]` (0 prior knowledge).
    - Adds conservative inflation `d_eff_t = d_nom_t + eps_t`.
    - Checks hard pathwise barrier `S_{t-1} + alpha < 1`: if exhausted, forces full-set clamp (`e_t = 0`).
    - Otherwise suffers miscoverage `e_t = 1{score_t > q_hat_t + d_eff_t}`.
    - Guarantees `S_t >= 0` (`W_t <= B`, `0` violations) across every round `t = 1..T`.
    """
    n = len(scores)
    if len(d_nom_schedule) != n or len(eps_schedule) != n:
        raise ValueError("scores, d_nom_schedule, and eps_schedule must share equal length")
    if not (Fraction(0) < alpha < Fraction(1)):
        raise ValueError("alpha must satisfy 0 < alpha < 1")
    if budget_b < 0:
        raise ValueError("budget_b must be >= 0")

    st = BudgetState(k=0, M=Fraction(0), S=budget_b, clamps=0, violations=0)
    records: list[TraceStepRecord] = []
    history: list[Fraction] = []
    total_delta = Fraction(0)
    total_excess = Fraction(0)
    max_w = Fraction(0)
    min_s = budget_b

    for idx in range(n):
        sc = _require_fraction(scores[idx], "score")
        d_nom = _require_fraction(d_nom_schedule[idx], "d_nom")
        eps = _require_fraction(eps_schedule[idx], "eps")
        q_hat = empirical_upper_quantile(history, Fraction(1) - alpha) if history else Fraction(0)
        d_eff = d_nom + eps
        threshold = q_hat + d_eff
        raw_err = sc > threshold
        clamped = hard_clamp_needed(st.S, alpha)
        st = hard_step(alpha, st, raw_err)
        eff_err = 0 if clamped else (1 if raw_err else 0)
        w_k = st.M - alpha * st.k
        step_excess = clamp_penalty_size if clamped else (c1 * d_eff if d_eff >= 0 else Fraction(0))
        if not clamped and step_excess > c2 * d_eff and d_eff >= 0:
            step_excess = c2 * d_eff
        total_delta += d_eff
        total_excess += step_excess
        if w_k > max_w:
            max_w = w_k
        if st.S < min_s:
            min_s = st.S
        records.append(
            TraceStepRecord(
                k=st.k,
                raw_err=raw_err,
                clamped=clamped,
                effective_err=eff_err,
                M=st.M,
                S=st.S,
                W=w_k,
                delta=d_eff,
                excess=step_excess,
            )
        )
        history.append(sc)

    return TraceResult(
        final_state=st,
        steps=tuple(records),
        total_delta=total_delta,
        total_excess=total_excess,
        max_ville_excursion=max_w,
        min_slack=min_s,
    )
