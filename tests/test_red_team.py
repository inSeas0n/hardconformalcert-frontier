#!/usr/bin/env python3
"""4-Class Adversarial Red-Team Suite (`RT1`–`RT4`) for HardConformalCert (`arXiv:2611.22646`).

Verifies all four failure & sharpness regimes using exact `fractions.Fraction` arithmetic:
- RT1: Unclamped Soft ACI/PID Breach (`W1`: `S_soft = -9/10 < 0` vs. hard-clamped `S_hard = 1/10 >= 0`,
       plus multi-horizon adversarial burst streams with `0` hard violations).
- RT2: Under-Buffered Uniform Deficit (`delta < delta*` triggers excess blowup exceeding the
       balanced `Omega(T^{1/3})` 3-term AM-GM frontier `W3`: `12^3 = 1728`).
- RT3: Adversarial Hindsight Stopping (`W2`: `42 < 64 < 512` at `r=8`, `T^{1/2}/T^{1/3} = r`,
       and `W3` 2-term AM-GM `Omega(sqrt(T))` frontier `8^2 = 64`).
- RT4: Distribution-Shift Empirical Slack Stress (non-stationary score jumps with bounded error
       `eps_t <= kappa * d_nom_t` preserve `S_k >= 0` with `0` violations while unpadded empirical
       quantiles lose oracle domination).
"""

from __future__ import annotations

from fractions import Fraction

from hard_conformal import (
    ConformalRegime,
    adaptive_empirical_step,
    hard_clamp_needed,
    hindsight_amgm_metrics,
    run_adaptive_hard_conformal,
    run_hard_trace,
    run_soft_trace,
    schedule_inflation,
    trichotomy_metrics,
    uniform_amgm_metrics,
)


def test_rt1_unclamped_soft_breach_vs_hard_clamp() -> None:
    """RT1: Unclamped soft conformal breaches M_k <= alpha*k + B while hard-clamped preserves S_k >= 0."""
    # Exact W1 witness (alpha=1/10, B=1/2, k=3, M_prev=4/5, step 4 raw error)
    alpha = Fraction(1, 10)
    budget_b = Fraction(1, 2)
    m_prev = Fraction(4, 5)
    s_prev = alpha * 3 + budget_b - m_prev
    assert s_prev == Fraction(0)
    assert hard_clamp_needed(s_prev, alpha) is True

    soft_w1 = run_soft_trace(alpha, budget_b, [True], init_k=3, init_m=m_prev)
    hard_w1 = run_hard_trace(alpha, budget_b, [True], init_k=3, init_m=m_prev)
    assert soft_w1.S == Fraction(-9, 10)
    assert soft_w1.S < 0
    assert soft_w1.violations == 1
    assert hard_w1.S == Fraction(1, 10)
    assert hard_w1.S >= 0
    assert hard_w1.clamps == 1
    assert hard_w1.violations == 0

    # Multi-horizon adversarial burst stress (every 3rd round miscoverage -> rate 1/3 > alpha = 1/10)
    for horizon in (32, 128, 512):
        burst_stream = [(t % 3 == 0) for t in range(horizon)]
        soft_res = run_soft_trace(alpha, budget_b, burst_stream)
        hard_res = run_hard_trace(alpha, budget_b, burst_stream)
        assert soft_res.S < 0
        assert soft_res.violations > 0
        assert hard_res.S >= 0
        assert hard_res.violations == 0
        assert hard_res.M <= alpha * horizon + budget_b
        assert hard_res.clamps > 0


def test_rt2_under_buffered_uniform_deficit_exceeds_omega_t_third() -> None:
    """RT2: Any safety buffer decaying faster than Theta(T^{-2/3}) violates the Omega(T^{1/3}) frontier."""
    # Exact W3 uniform tightness at T=8, v1=1, C=32, delta*=1 => cost=12, 12^3=1728
    w3_opt = uniform_amgm_metrics(Fraction(8), Fraction(1), Fraction(32), Fraction(1))
    assert w3_opt["cost_unif"] == Fraction(12)
    assert w3_opt["cost_unif_cubed"] == Fraction(1728)
    assert w3_opt["amgm_rhs"] == Fraction(1728)
    assert w3_opt["is_tight"] is True
    assert w3_opt["lower_bound_holds"] is True

    # Under-buffering (delta = 1/2, 1/4, 1/8 < 1) causes strict cubic blowup above 1728
    for under_delta in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8)):
        under = uniform_amgm_metrics(Fraction(8), Fraction(1), Fraction(32), under_delta)
        assert under["lower_bound_holds"] is True
        assert under["is_tight"] is False
        assert under["cost_unif"] > w3_opt["cost_unif"]
        assert under["gap_cubed"] > 0

    # Scaling sweep T = r^6: under-buffered delta = r^{-5} << r^{-4} = T^{-2/3} blows up as r^4 >> r^2
    for r in (7, 8, 10, 12):
        horizon_t = Fraction(r ** 6)
        opt_delta = Fraction(1, r ** 4)  # Theta(T^{-2/3}) -> cost = r^2 + r^2 = 2 r^2
        fast_decay_delta = Fraction(1, r ** 5)  # Theta(T^{-5/6}) -> cost = r + r^4 >> 2 r^2
        opt_m = uniform_amgm_metrics(horizon_t, Fraction(1), Fraction(1), opt_delta)
        bad_m = uniform_amgm_metrics(horizon_t, Fraction(1), Fraction(1), fast_decay_delta)
        assert opt_m["lower_bound_holds"] is True
        assert bad_m["lower_bound_holds"] is True
        assert bad_m["cost_unif"] > opt_m["cost_unif"]
        assert bad_m["cost_unif"] > Fraction(r ** 3)  # Strictly worse than even hindsight r^3!


def test_rt3_adversarial_hindsight_stopping_gap() -> None:
    """RT3: Adversarial hindsight stopping exposes the exact Theta(sqrt(T)) vs Theta(T^{1/3}) gap."""
    # Exact W2 trichotomy witness at r=8 (T=8^6=262,144): 42 < 64 < 512
    w2 = trichotomy_metrics(Fraction(8))
    assert w2["log_proxy"] == Fraction(42)
    assert w2["uniform_scale"] == Fraction(64)
    assert w2["hindsight_scale"] == Fraction(512)
    assert w2["horizon_T"] == Fraction(262144)
    assert w2["ratio_hind_over_unif"] == Fraction(8)
    assert w2["strict_trichotomy"] is True

    # Exact W3 hindsight tightness at T=4, v1=1, K=4, delta*=1 => cost=8, 8^2=64
    w3_h = hindsight_amgm_metrics(Fraction(4), Fraction(1), Fraction(4), Fraction(1))
    assert w3_h["cost_hind"] == Fraction(8)
    assert w3_h["cost_hind_sq"] == Fraction(64)
    assert w3_h["amgm_rhs"] == Fraction(64)
    assert w3_h["is_tight"] is True
    assert w3_h["lower_bound_holds"] is True

    # Across horizons T = r^6 (r = 7..14), cumulative schedule costs strictly obey log << T^{1/3} << sqrt(T)
    for r in range(7, 15):
        horizon_t = r ** 6
        cum_fixed = horizon_t * schedule_inflation(ConformalRegime.FIXED_HORIZON, r, 1)
        cum_unif = horizon_t * schedule_inflation(ConformalRegime.UNIFORM_OVER_K, r, 1)
        cum_hind = horizon_t * schedule_inflation(ConformalRegime.HINDSIGHT_WORST_CASE, r, 1)
        assert Fraction(0) < cum_fixed < cum_unif < cum_hind
        assert cum_hind / cum_unif == Fraction(r)


def test_rt4_distribution_shift_empirical_slack_stress() -> None:
    """RT4: Distribution-free empirical tracking degrades gracefully under shift with 0 budget breaches."""
    # Stepwise P4 domination & bounded excess vs. unpadded failure
    padded = adaptive_empirical_step(
        q_star=Fraction(1),
        q_hat=Fraction(9, 10),
        eps=Fraction(1, 10),
        d_nom=Fraction(1, 5),
        c2=Fraction(2),
        kappa=Fraction(1, 2),
        padded=True,
    )
    unpadded = adaptive_empirical_step(
        q_star=Fraction(1),
        q_hat=Fraction(9, 10),
        eps=Fraction(1, 10),
        d_nom=Fraction(1, 5),
        c2=Fraction(2),
        kappa=Fraction(1, 2),
        padded=False,
    )
    assert padded["dominates_oracle"] is True
    assert padded["within_cap"] is True
    assert padded["overhead_factor"] == Fraction(2)
    assert unpadded["dominates_oracle"] is False  # Unpadded fails oracle domination!

    # End-to-end 96-step non-stationary distribution-shift stream (3 regime shifts)
    scores: list[Fraction] = []
    for t in range(96):
        if t < 32:
            # Stationary regime around [0.2, 0.9]
            scores.append(Fraction((t * 17) % 10 + 1, 10))
        elif t < 64:
            # Sudden upward shift (+1.5) simulating severe covariate shift
            scores.append(Fraction(3, 2) + Fraction((t * 13) % 10 + 1, 10))
        else:
            # Oscillatory heavy-tail regime
            scores.append(Fraction(5, 1) if t % 4 == 0 else Fraction(2, 5))

    alpha = Fraction(1, 10)
    budget_b = Fraction(1)
    kappa = Fraction(1, 2)
    d_nom_sched = [Fraction(1, 5) for _ in scores]
    eps_sched = [kappa * d for d in d_nom_sched]  # eps_t = kappa * d_nom_t

    res = run_adaptive_hard_conformal(
        scores=scores,
        alpha=alpha,
        budget_b=budget_b,
        d_nom_schedule=d_nom_sched,
        eps_schedule=eps_sched,
        c1=Fraction(1),
        c2=Fraction(2),
    )
    assert res.final_state.k == 96
    assert res.final_state.violations == 0
    assert res.min_slack >= 0
    assert res.max_ville_excursion <= budget_b
    # Every single step preserved S_k >= 0 and W_k <= B without prior knowledge of score distribution
    for rec in res.steps:
        assert rec.S >= 0
        assert rec.W <= budget_b
        assert rec.S == budget_b - rec.W
