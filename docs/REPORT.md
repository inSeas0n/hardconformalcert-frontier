# HardConformalCert Technical Report: Pure-`Init` Lean `4.37.0` Formalization of Hard Coverage Constraints in Online Conformal Prediction (`arXiv:2611.22646`)

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X` · `https://jordanendres.com`)
**AI Assistance:** Developed with AI assistance from Gemini 4 Neon (XHigh); every Lean `4.37.0` proof, axiom pin, negative control, golden-vector parity test, and 5-kernel replay was independently machine-verified (`0 B` GPU).
**Non-Affiliation Disclaimer:** Independent personal research; not affiliated with, endorsed by, or sponsored by the author of `arXiv:2611.22646`, George Mason University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Problem Formulation & Motivation

Standard online conformal prediction methods such as Adaptive Conformal Inference (Gibbs & Candès, 2021) and Conformal PID Control (Angelopoulos, Candès, & Tibshirani, 2023) achieve distribution-free *asymptotic* long-run coverage under arbitrary distribution shift, yet permit arbitrary transient miscoverage bursts over finite deployment horizons. In safety-critical sequential systems, practitioners instead enforce a **hard pathwise coverage constraint** requiring cumulative miscoverages $`M_k = \sum_{t=1}^k e_t`$ ($`e_t = \mathbf{1}\{Y_t \notin C_t\} \in \{0, 1\}`$) to stay within an explicit budget $`M_k \le \alpha k + B`$ at every round $`k \le T`$, equivalently maintaining nonnegative budget slack $`S_k = \alpha k + B - M_k \ge 0`$.

Liu (2026, `arXiv:2611.22646`) proved that preserving this hard pathwise constraint incurs an unavoidable cumulative excess prediction-set size even under i.i.d. data and exact oracle knowledge of the score distribution, governed by a sharp **3-regime minimax trichotomy**:

- **Fixed horizon known in advance:** $`\Theta(\log T)`$ expected cumulative excess size;
- **Uniform over all fixed times $`k \le T`$:** $`\Theta(T^{1/3})`$ largest expected cumulative excess size;
- **Adversarial hindsight stopping:** $`\Theta(\sqrt{T})`$ expected worst realized excess size.

Moreover, Liu (2026) showed that these optimal rates can be attained distribution-free using past empirical scores without prior knowledge of the score law. **`HardConformalCert`** delivers a Pure-`Init` Lean `4.37.0` (de Moura & Ullrich, 2021) formalization of these five structural pillars (`P1`–`P5`), consuming verbatim vendored `ConstellationCore v2.0.0` (`RatQ`, `LinAlg`, `FinSum`, `CertComb`, `RatInterval`, `WireJson`; `44` canon refs across `6` pillars, `0` duplicate candidates, `PIN_VERIFIED`), paired with a zero-dependency exact-rational Python reference engine, `128/128` golden-vector parity, `4/4` red-team stress classes (`RT1`–`RT4`), and a read-only Channel-1 Connectome Evergreen Control Barrier Function (Ames et al., 2019) and Ville excursion audit.

---

## 2. Five-Pillar Pure-`Init` Lean `4.37.0` Architecture & Axiom Audit

All `17` positive Pure-`Init` Lean `4.37.0` modules under `lean/` (`16` project-owned + `1` vendored `ConstellationCoreSingle.lean v2.0.0`, `59/59` Lake jobs, `-DwarningAsError=true -Dwarn.sorry=true`) compile with `0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 Classical.choice`, and `0 Quot.sound`. Every project-owned public theorem (`74` total) is audited in `lean/VerifyAxioms.lean` (`4` zero-axiom `[]`, `70` `[propext]`), plus `438` vendored canon theorems (`512` public theorems total).

| Namespace | Module Scope | Zero-Axiom `[]` | `[propext]` | Total Public | Disallowed Axioms |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `HardConformalCert` | `lean/HardConformalCert.lean` (root capstone & `WireJson` hygiene) | `2` | `1` | `3` | `0` |
| `HardConformalCert.Core` | `lean/HardConformalCert/Core.lean` (ordered-rational, `FinSum`, AM-GM algebra) | `0` | `36` | `36` | `0` |
| `HardConformalCert.Proofs` | `lean/HardConformalCert/Proofs/*.lean` (Pillars `P1`–`P5`, `W1`–`W3`) | `2` | `33` | `35` | `0` |
| **Project-Owned Total** | **`16` project-owned Lean modules (`lean/VerifyAxioms.lean`)** | **`4`** | **`70`** | **`74`** | **`0`** |
| `ConstellationCore` (Vendor) | `lean/Vendor/ConstellationCoreSingle.lean` (`v2.0.0`, excluded from Tier-1) | — | — | `438` | `0` |
| **Full Tower Total** | **`17` positive Pure-`Init` Lean modules** | — | — | **`512`** | **`0`** |

### 2.1 Pillar P1 — Hard Pathwise Budget Envelope & Full-Set Clamp Necessity (`HC01`, `HC02`, `W1`)

- **Core Algebraic Recurrence:** `HardConformalCert.Proofs.p1_slack_step_algebra` proves the exact single-step equivalence $`\alpha(k + 1) + B - (M + e) \approx (\alpha k + B - M) + \alpha - e`$.
- **Single-Step & Inductive Trace Invariance:** `HardConformalCert.Proofs.hc01_single_step_hard_budget_invariant`, `HardConformalCert.Proofs.p1_hardStep_preserves_invariant`, and `HardConformalCert.Proofs.hc01_inductive_trace_hard_budget_invariant` establish by structural induction over arbitrary finite miscoverage traces `trace : List Bool` that the hard-clamped tracker preserves `HardBudgetInvariantSpec` ($`S_k \ge 0`$, $`M_k \le \alpha k + B`$) with `0` violations.
- **Full-Set Clamping Necessity:** `HardConformalCert.Proofs.hc02_full_set_clamp_necessity` and `HardConformalCert.Proofs.hc02_exhaustion_unclamped_breaches_budget` prove that whenever $`S_{k-1} + \alpha < 1`$, any unclamped miscoverage ($`e_k = 1`$) strictly forces $`S_k < 0`$ and $`M_k > \alpha k + B`$.
- **Finite-Sum & Interval Bridges + Witness `W1`:** `HardConformalCert.Proofs.p1_cumMiscovInt_bounds` bounds integer cumulative miscoverages in $`[0, k]`$ via `ConstellationCore.FinSum`; `HardConformalCert.Proofs.p1_slack_interval_enclosure` encloses one-step slack inside `ConstellationCore.RatInterval`; and zero-axiom `HardConformalCert.Proofs.p1_w1_soft_breach_vs_hard_clamp` certifies witness `W1` ($`\alpha = 1/10, B = 1/2, k = 4, M_3 = 4/5 \implies S_{\mathrm{soft}} = -9/10 < 0`$ vs. $`S_{\mathrm{hard}} = 1/10 \ge 0`$).

### 2.2 Pillar P2 — Regularity Size-Coverage Coupling & `FinSum` Bracketing (`HC03`, `HC04`)

- **Pointwise Monotonicity & Interval Containment:** `HardConformalCert.Proofs.hc03_monotone_regularity_coupling` certifies nonnegativity, exact zero preservation ($`\delta_1 = 0 \implies \Delta_1 = 0`$), and strict positivity for $`\delta_2 > \delta_1 \ge 0`$ under $`0 < c_1 \le c_2`$; `HardConformalCert.Proofs.hc03_excess_in_qinterval` and `HardConformalCert.Proofs.p2_excess_interval_minkowski_sum` lift regularity to `ConstellationCore.RatInterval` enclosures and Minkowski sums.
- **Arbitrary-Horizon Cumulative Bracketing:** `HardConformalCert.Proofs.hc04_two_step_bracketing`, `HardConformalCert.Proofs.hc04_finsum_cumulative_bracketing`, `HardConformalCert.Proofs.p2_finsum_int_scaled_bracketing`, and `HardConformalCert.Proofs.p2_constant_inflation_cumulative_bounds` prove exact cumulative bracketing $`c_1 \sum_{t} \delta_t \le \sum_{t} \Delta_t \le c_2 \sum_{t} \delta_t`$ over arbitrary horizons `n : Nat`.

### 2.3 Pillar P3 — Exact Algebraic 3-Regime Trichotomy & Rational AM-GM Lower Bounds (`HC05`–`HC08`, `W2`, `W3`)

- **Algebraic Trichotomy Separation (`HC05`, `HC06`, `W2`):** Setting $`T = r^6`$ (justified algebraically by `HardConformalCert.Proofs.hc05_trichotomy_r6_horizon_roots`, proving $`(r^2)^3 = T`$ and $`(r^3)^2 = T`$), `HardConformalCert.Proofs.hc05_algebraic_trichotomy_separation` proves $`0 < 6(r - 1) < r^2 < r^3`$ for all $`r \ge 7`$ via the positive gap $`r(r - 6) + 6 > 0`$. `HardConformalCert.Proofs.hc06_uniform_vs_hindsight_ratio` proves $`u^3 / u^2 = u > 1`$ for $`u = T^{1/6} > 1`$, and `HardConformalCert.Proofs.p3_w2_trichotomy_r8_witness` certifies `W2` at $`r = 8`$ ($`T = 262{,}144`$: $`42 < 64 < 512`$).
- **Exact 3-Term Rational AM-GM Uniform Lower Bound (`HC07`, `W3`):** Built on the positive-sum integer polynomial identity `HardConformalCert.Core.hcInt_three_term_amgm_id` ($`27 a^2 b + (a - b)^2(8a + b) = (2a + b)^3`$) lifted via `HardConformalCert.Core.hcRat_three_term_amgm`, `HardConformalCert.Proofs.hc07_uniform_omega_t_third_lower_bound` certifies $`(T v_1 \delta + C / (T \delta^2))^3 \ge \frac{27}{4} v_1^2 C T`$ ($`\Omega(T^{1/3})`$) for all positive rationals, while `HardConformalCert.Proofs.hc07_uniform_amgm_tightness_at_balance` proves exact equality when $`T^2 v_1 \delta^3 = 2C`$.
- **Exact 2-Term Rational AM-GM Hindsight Lower Bound (`HC08`, `W3`):** Built on `HardConformalCert.Core.hcInt_two_term_amgm_id` ($`(u - v)^2 + 4uv = (u + v)^2`$) and `HardConformalCert.Core.hcRat_two_term_amgm`, `HardConformalCert.Proofs.hc08_hindsight_omega_sqrt_t_lower_bound` proves $`(T v_1 \delta + K / \delta)^2 \ge 4 v_1 K T`$ ($`\Omega(\sqrt{T})`$) with exact equality proved in `HardConformalCert.Proofs.hc08_hindsight_amgm_tightness_at_balance`. `HardConformalCert.Proofs.p3_w3_amgm_tightness_witness` certifies both exact tightness points (`W3`: $`12^3 = 1728`$ and $`8^2 = 64`$).

### 2.4 Pillar P4 — Distribution-Free Adaptive Empirical-Quantile Domination (`HC09`)

- `HardConformalCert.Proofs.hc09_empirical_quantile_domination` certifies that under bounded estimation error $`|\hat{q}_t - q^*| \le \epsilon_t \le \kappa \delta_t`$, padding the inflation to $`\delta_{\mathrm{eff}} = \delta_t + \epsilon_t`$ guarantees conservative oracle domination $`\hat{q}_t + \delta_t + \epsilon_t \ge q^* + \delta_t`$ while capping per-step excess at $`c_2(1 + 2\kappa)\delta_t`$.
- `HardConformalCert.Proofs.p4_qstar_in_empirical_interval` links the estimation bound directly to `ConstellationCore.RatInterval.widenPad`; `HardConformalCert.Proofs.p4_empirical_excess_pos`, `HardConformalCert.Proofs.p4_cumulative_empirical_excess_bound`, and `HardConformalCert.Proofs.p4_zero_error_recovers_oracle` establish strict positivity, `Fin n` cumulative scaling, and exact oracle recovery at $`\epsilon_t = \kappa = 0`$.

### 2.5 Pillar P5 — Channel-1 Connectome Evergreen CBF & Ville Barrier Bridge (`HC10`) & Capstone

- `HardConformalCert.Proofs.p5_slack_ville_isomorphism` establishes the exact algebraic isomorphism $`S_k = B - W_k`$ and $`S_k \ge 0 \iff W_k \le B`$ for the Ville excursion process $`W_k = M_k - \alpha k`$.
- `HardConformalCert.Proofs.hc10_channel1_cbf_ville_bridge` directly consumes `ConstellationCore.RatQ.cbf_discrete_margin_preserve` to prove discrete Evergreen CBF forward invariance ($`h_k \ge (1 - \gamma) h_{k-1} \ge 0`$, Ames et al., 2019) implies $`W_k \le B`$.
- `HardConformalCert.Proofs.p5_evergreen_surface_cap_safety`, `HardConformalCert.Proofs.p5_k_step_cbf_forward_invariance`, and zero-axiom `HardConformalCert.Proofs.p5_connectome_surface_cap_witness` verify $`k`$-step surface-cap invariance for Connectome's cap $`S^* = 200/3`$.
- Finally, `HardConformalCert.hardconformalcert_wire_json_lf_hygiene`, `HardConformalCert.hardconformalcert_golden_rows_lf_hygiene`, and `HardConformalCert.hardconformalcert_frontier_complete_pack` unite all five pillars, `W1`–`W3`, and `WireJson` LF hygiene in one root capstone.

---

## 3. Exact-Rational Golden-Vector Parity, Red-Team Suite (`RT1`–`RT4`), & Channel-1 Audit

1. **128 / 128 Balanced Golden-Vector Parity (`artifacts/parity_receipt.json`):** `lean/EmitGoldenVectors.lean` emits `128` deterministic exact-rational vectors (`8` balanced families × `16` vectors covering every pillar, boundary, witness, and fail-closed rejection branch) via `ConstellationCore.WireJson`. Independent recomputation in zero-dependency `python/hard_conformal.py` (`python/verify_parity.py --strict`) achieves **`128 / 128` exact matches**, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, and fails closed on corrupted outputs.
2. **Four-Class Adversarial Red-Team Suite (`tests/test_red_team.py`, `4/4` PASS):**
   - **RT1 (Unclamped Soft Breach):** Confirms soft tracking breaches `W1` (`S_soft = -9/10 < 0`) and multi-horizon burst streams (`T in {32, 128, 512}`), while hard clamping maintains `0` violations and $`M_k \le \alpha k + B`$.
   - **RT2 (Under-Buffered Uniform Deficit):** Confirms safety buffers decaying faster than $`\Theta(T^{-2/3})`$ suffer strict cubic blowup above `W3` (`12^3 = 1728`) and grow as $`\Theta(r^4) \gg \Theta(r^2)`$.
   - **RT3 (Adversarial Hindsight Stopping):** Confirms `W2` (`42 < 64 < 512`), `W3` hindsight tightness (`8^2 = 64`), and exact $`\Theta(\sqrt{T}) / \Theta(T^{1/3}) = r`$ separation across $`r \in \{7..14\}`$.
   - **RT4 (Distribution-Shift Empirical Slack Stress):** Confirms 96-step non-stationary distribution-shift execution via `run_adaptive_hard_conformal` achieves `0` budget violations and $`W_k \le B`$ at every step without prior score-distribution knowledge, while unpadded empirical quantiles fail oracle domination.
3. **Read-Only Channel-1 Connectome Audit (`artifacts/channel1_hard_conformal_audit.json`):** Using a disposable `TemporaryDirectory()` SQLite snapshot (`?mode=ro`, `PRAGMA query_only = ON`, `0` writes, `0 B` GPU), `scripts/channel1_connectome_hard_conformal_audit.py` audited `75` live resolved Connectome EV calibration predictions across `4` domains (`15` raw miscoverages). Under $`(\alpha = 1/10, B = 1/2)`$, unclamped soft tracking suffered **`34` pathwise budget violations** ($`S_{\mathrm{soft}} = -7`$), whereas hard-clamped conformal enforced **`0` violations** ($`S_{\mathrm{hard}} = 0, M = 8, W = 1/2 \le B`$, `24` clamps). Simultaneously, Connectome's live Evergreen surface cap ($`S^* = 200/3`$, `active_surface_S_eff = 31`, `259` specs, `0` alerts, `dag_acyclic = true`) maintained headroom $`h = 107/3 \ge 428/15`$ (`cbf_preserved = true`, `ville_safe = true`).

---

## 4. Verification Summary & Dual-TCB Governance

- **Palomar 5-Kernel Replay:** `37` headline theorems (`36` anonymous `example`s) in `lean/Challenge.lean` replay cleanly across `5/5` independent Lean 4 kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) at `KERNEL_PARANOID`.
- **Negative Controls (`9/9`):** All `9` lowercase files in `lean/neg/neg_01..09.lean` fail genuinely with `rc = 1` (`0` literal `sorry`).
- **Anti-Goodhart Dual TCB:** Tier-1 `SecuritySpec.lean` occupies `39 / 4,716` project-owned code LOC (**`0.8270% <= 5.00%`**), excluding `5,726` LOC of vendored `ConstellationCore v2.0.0` (`10,442` full-repo LOC, `0.3735%`, `0`-LOC Lean delta vs. `rc trust-audit boundary` at `beta_audit = 0.0000%`, `8/8` hard-negative self-tests).

---

## References

1. Mingrui Liu (2026). *The Price of Hard Coverage Constraints in Online Conformal Prediction*. arXiv preprint arXiv:2611.22646.
2. Isaac Gibbs and Emmanuel J. Candès (2021). *Adaptive Conformal Inference Under Distribution Shift*. Advances in Neural Information Processing Systems 34 (NeurIPS 2021), pp. 1660–1672. arXiv:2106.00170.
3. Anastasios N. Angelopoulos, Emmanuel J. Candès, and Ryan J. Tibshirani (2023). *Conformal PID Control for Time Series Prediction*. Advances in Neural Information Processing Systems 36 (NeurIPS 2023), pp. 23047–23074. arXiv:2307.16895.
4. Aaron D. Ames, Samuel Coogan, Magnus Egerstedt, Gennaro Notomista, Koushil Sreenath, and Paulo Tabuada (2019). *Control Barrier Functions: Theory and Applications*. 2019 18th European Control Conference (ECC), pp. 3420–3431. DOI: 10.23919/ECC.2019.8796030.
5. Leonardo de Moura and Sebastian Ullrich (2021). *The Lean 4 Theorem Prover and Programming Language*. In Automated Deduction – CADE 28, Lecture Notes in Computer Science, vol. 12699, pp. 625–635. Springer. DOI: 10.1007/978-3-030-79876-5_37.
