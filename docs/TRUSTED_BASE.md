# Trusted Computing Base & Anti-Goodhart Dual-TCB Accounting (`HardConformalCert`)

This document defines the exact verification boundary for **`HardConformalCert v1.0.0`** (`arXiv:2611.22646`) and enforces **Anti-Goodhart Dual-TCB accounting**: verbatim vendored canon (`lean/Vendor/ConstellationCoreSingle.lean`, `ConstellationCore v2.0.0`) is strictly excluded from both the Tier-1 numerator and the project-owned denominator, preventing denominator inflation from disguising an oversized specification surface.

## 1. Four-Strata Project-Owned & Five-Strata Full-Repo TCB Breakdown

Measured programmatically by `python -B scripts/trust_audit.py --self-test --write artifacts/trust_boundary_report.json --pretty` after source freeze (`24` project-owned code files + `1` vendored canon file = `25` total files; `lean/neg/` excluded as intentionally failing negative controls):

| Stratum | Scope | Code LOC | Share of Project (`4,716` LOC) | Share of Full Repo (`10,442` LOC) | Audit Role |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Stratum 1 (Tier-1 Spec)** | `lean/HardConformalCert/Spec/SecuritySpec.lean` (transitive import closure = `39` LOC; imports only `Vendor.ConstellationCoreSingle`) | **`39`** | **`0.8270%`** (`<= 5.00%`) | `0.3735%` | **Human-reviewed normative specification** (8 declarative `Prop` definitions, `0` orphaned) |
| **Stratum 2 (Tier-2 Models)** | `lean/HardConformalCert/Core.lean` (`469`), `Spec/{HardBudgetEnvelope 74, PriceTrichotomy 40, Channel1BarrierBridge 35, SizeCoverageCoupling 33, AdaptiveScoreTracking 31}.lean` | `682` | `14.4614%` | `6.5313%` | Executable exact-rational models, witness definitions, and algebraic helpers |
| **Stratum 3 (Disjoint Proofs)** | `Proofs/{PriceTrichotomy 355, HardBudgetEnvelope 264, AdaptiveScoreTracking 143, SizeCoverageCoupling 87, Channel1BarrierBridge 74}.lean`, `HardConformalCert.lean` (`70`), `Challenge.lean` (`275`), `VerifyAxioms.lean` (`149`), `EmitGoldenVectors.lean` (`401`) | `1,818` | `38.5496%` | `17.4105%` | Machine-checked Lean `4.37.0` proofs, axiom pins, and JSON golden-vector emitter |
| **Stratum 4 (Safe Host Code)** | `python/{hard_conformal 371, verify_parity 280}.py`, `scripts/{verify_all 401, trust_audit 364, channel1_connectome_hard_conformal_audit 240, build_comparator 99}.py`, `tests/{test_hardconformalcert 285, test_red_team 137}.py` | `2,177` | `46.1620%` | `20.8485%` | Zero-dependency stdlib Python (`fractions.Fraction`), parity checks, red-team suite, audits |
| **4-Strata Project Total** | **All project-owned Lean + Python (`24` files)** | **`4,716`** | **`100.0000%`** | `45.1638%` | **Anti-Goodhart denominator for Tier-1 `<= 5.00%` gate** |
| **Stratum 5 (Vendored Canon)** | `lean/Vendor/ConstellationCoreSingle.lean` (`ConstellationCore v2.0.0`, `7,131` raw lines, `318,445` bytes, SHA-256 `70b26e3c...df3044`) | `5,726` | *Excluded* | `54.8362%` | Verbatim unmodified shared Pure-`Init` proof canon (`PIN_VERIFIED`, `44` refs, `0` duplicates) |
| **5-Strata Full-Repo Total** | **All `25` Lean + Python code files** | **`10,442`** | — | **`100.0000%`** | Complete repository code inventory |

### Transitive Tier-1 Import Closure

`lean/HardConformalCert/Spec/SecuritySpec.lean` imports **only** `Vendor.ConstellationCoreSingle` (`0` project-owned Tier-2 imports). Therefore, the transitive project-owned Tier-1 import closure equals `39` LOC (`0.8270% <= 5.00%`). Every one of its 8 normative specifications is universally discharged in `lean/HardConformalCert/Proofs/` and mirrored in `lean/Challenge.lean` (`0` orphaned predicates).

## 2. Exact Reconciliation with `rc trust-audit boundary`

Running `rc trust-audit boundary . --exclude-dir neg --pretty` (archived redacted at `artifacts/rc_trust_boundary_receipt.json`) yields:

- **Verdict:** `PASS_BOUNDARY_WITHIN_BUDGET`, `beta_audit = 0.0000%` (`limit 5.00%`), `sorry_count = 0`, `critical_lean_hole_count = 0`, `boundary_loc = 0`, `gpu_vram_mib = 0`.
- **Files scanned:** `25` total (`17` Lean + `8` Python) — exact 1:1 match with `scripts/trust_audit.py`.
- **Lean LOC reconciliation:** `39 + 682 + 1,818 + 5,726 = 8,265` == `rc machine_verified_loc = 8,265` (**`0`-LOC Lean delta**).
- **Python LOC reconciliation:** `scripts/trust_audit.py` counts `2,177` Python code LOC via `tokenize` (stripping standalone docstrings), while `rc trust-audit boundary` counts `2,171` (`6`-LOC difference on multi-line parenthesized string/docstring boundaries).

## 3. Kernel Replay, Axiom Ceiling & Hard-Negative Scanner Self-Tests

1. **Five-Kernel Independent Replay (`KERNEL_PARANOID`):** All `37` headline theorems pinned in `lean/Challenge.lean` are exported and independently replayed across `5/5` Lean 4 kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) with zero `sorryAx`, zero `native_decide`, zero `Classical.choice`, and zero `Quot.sound` (strictly $`\subseteq \{\mathrm{propext}\}`$).
2. **Eight Hard-Negative Scanner Self-Tests (`8/8` PASS):** `scripts/trust_audit.py --self-test` verifies `anti_goodhart_vendor_excluded` (a 600-LOC vendored canon cannot rescue a `20%` project-owned Tier-1 breach), Lean hole detection after `"--"` string literals, escaped-quote char literals, primed identifiers (`s'`), and nested `/- ... -/` block comments, plus zero-exemption Python `tokenize` detection of `eval()`, `os.system()`, and `subprocess.run(..., shell=True)` while accepting benign string literals.
3. **Nine Lowercase Negative Controls (`lean/neg/neg_01..09.lean`, `9/9` genuine `rc = 1`):** Refute false claims across all five pillars (`P1`–`P5`), concrete witnesses (`W1`–`W3`), and the `Classical.choice` axiom ceiling without using literal `sorry`.

## 4. Modeling Boundaries & Explicit Assumptions

- **Pure-Rational Algebraic Formulation:** All Lean proofs operate over exact rationals (`ConstellationCore.RatQ`) and finite integer/rational sums (`ConstellationCore.FinSum`, `ConstellationCore.LinAlg.sumFinRatQ`), avoiding floating-point rounding and transcendental axioms (`0` Mathlib). In Pillar P3, the logarithmic regime comparison uses the exact rational tangent upper bound $`\ln(r^6) = 6\ln r \le 6(r - 1)`$ for $`T = r^6`$ ($`r \ge 7`$), which algebraically certifies $`0 < 6(r - 1) < r^2 = T^{1/3} < r^3 = T^{1/2}`$ without requiring real-analytic `Real.log`.
- **Distribution-Free Minimax & Regularity Abstraction:** Following `arXiv:2611.22646`, Pillar P2 models the coverage-to-prediction-set-size regularity condition as a two-sided linear envelope $`\Delta_t \in [c_1 \delta_t, c_2 \delta_t]`$ ($`0 < c_1 \le c_2`$), and Pillar P3 proves the exact deterministic rational AM-GM minimax tradeoffs underlying the $`\Omega(T^{1/3})`$ uniform and $`\Omega(\sqrt{T})`$ hindsight lower bounds; stochastic concentration inequalities generating the empirical quantile error bound $`|\hat{q}_t - q^*| \le \epsilon_t`$ are treated as explicit theorem hypotheses in Pillar P4 (`EmpiricalStepParams`).
- **Host Parity Boundary:** The Python reference engine (`python/hard_conformal.py`) executes exact stdlib `fractions.Fraction` arithmetic and is cross-checked bit-for-bit against Lean-emitted `artifacts/golden_vectors.json` across `128/128` balanced vectors (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).
- **Read-Only Telemetry Scope:** `scripts/channel1_connectome_hard_conformal_audit.py` reads local Connectome SQLite/JSON stores strictly in `?mode=ro` disposable snapshots (`0` writes) and falls back cleanly to a deterministic offline stream when local stores are absent (e.g., on clean CI runners).
