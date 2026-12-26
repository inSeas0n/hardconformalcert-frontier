<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="HardConformalCert v1.0.0: Pure-Init Lean 4.37.0 Verification of the Minimax Price of Hard Coverage Constraints in Online Conformal Prediction (arXiv:2611.22646)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`cbffiltercert-frontier`](https://doi.org/10.5281/zenodo.25638119) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# HardConformalCert: Pure-`Init` Lean `4.37.0` Verification of Hard Coverage Constraints in Online Conformal Prediction (`arXiv:2611.22646`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-128%2F128%20%28r%3D1.0%29-7C3AED)](artifacts/parity_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.8270%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formal verification and zero-dependency Python exact-rational reference engine for **Mingrui Liu ([`arXiv:2611.22646`](https://arxiv.org/abs/2611.22646))**, *"The Price of Hard Coverage Constraints in Online Conformal Prediction"*.

Consumes verbatim vendored **`ConstellationCore v2.0.0`** (`RatQ`, `LinAlg`, `FinSum`, `CertComb`, `RatInterval`, `WireJson`; `44` canon refs across `6` pillars, `0` duplicates, `PIN_VERIFIED`), certifies all five pillars (`P1`–`P5`) including the exact 3-regime minimax trichotomy and rational AM-GM lower bounds, and verifies **`128 / 128`** Lean-emitted balanced golden vectors bit-for-bit (`r = 1.0`, `0.0` drift).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean `4.37.0` Proof Tower (`lean/`)** | **59 / 59** Lake jobs (`17` positive modules: `16` project + `1` vendored `ConstellationCore v2.0.0`), **74** project public theorems (`4 []`, `70 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) + **438** canon = **512** total | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **36** anonymous `example`s, **37** `#guard_msgs` pins (`4 []`, `33 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Exact Lean-to-Python Golden Parity** | **128 / 128** balanced exact-rational vectors (`8` families × `16`) emitted via `ConstellationCore.WireJson`, verified 1:1 against zero-dep `python/hard_conformal.py` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) · [`python/hard_conformal.py`](python/hard_conformal.py) |
| **Red-Team Suite & Channel-1 Audit** | **4 / 4** adversarial red-team classes (`RT1`–`RT4`); read-only Channel-1 Connectome calibration & Evergreen CBF audit (`?mode=ro`, `0` writes, `0 B` GPU: `75` live resolved predictions, `0` hard violations vs. `34` soft breaches) | [`tests/test_red_team.py`](tests/test_red_team.py) · [`artifacts/channel1_hard_conformal_audit.json`](artifacts/channel1_hard_conformal_audit.json) |
| **Anti-Goodhart Dual TCB (`24` Project Files)** | **Tier-1:** `39` LOC (**`0.8270%`** `<= 5.00%` of `4,716` project LOC) · **Tier-2:** `682` LOC · **Proofs:** `1,818` LOC · **Safe Host:** `2,177` LOC · **Vendor (`5,726` LOC):** excluded (`10,442` full-repo, `0.3735%`, `0`-LOC Lean delta vs. `rc`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls & Governance Suite** | **9 / 9** lowercase `lean/neg/neg_01..09.lean` genuine kernel refutations (`rc = 1`, zero literal `sorry`); **8 / 8** hard-negative `trust_audit` self-tests; **14 / 14** pytest; `0` `ruff` / `ty` diagnostics; `rc trust-audit reuse-audit` `PIN_VERIFIED` (`44` refs, `0` duplicates) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`artifacts/verify_all_report.json`](artifacts/verify_all_report.json) |

## Five-Pillar Formal Tower (`lean/HardConformalCert/`)

| Pillar | Lean Module | Certified Theorems & Sharpness Witnesses (`arXiv:2611.22646`) | Theorems (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/HardConformalCert/Spec/SecuritySpec.lean) | Tier-1 normative declarative specification (`39` LOC, `0.8270%`, `0` orphaned): `HardBudgetInvariantSpec`, `FullSetClampNecessitySpec`, `SizeCoverageEnvelopeSpec`, `TrichotomySeparationSpec`, `UniformAmGmLowerBoundSpec`, `HindsightAmGmLowerBoundSpec`, `EmpiricalDominationSpec`, `Channel1EvergreenVilleSpec` | Spec (`0`) |
| **Core** | [`Core.lean`](lean/HardConformalCert/Core.lean) | Exact `RatQ` subtraction/order algebra, `sumFinRatQ` & `FinSum` bridges, and exact integer/rational 2-term & 3-term AM-GM polynomial identities | `36` (`0` / `36`) |
| **P1** | [`Proofs/HardBudgetEnvelope.lean`](lean/HardConformalCert/Proofs/HardBudgetEnvelope.lean) | **HC01–HC02 & W1:** single-step & arbitrary-trace inductive hard-budget preservation $`S_k \ge 0`$, full-set clamping necessity, `FinSum` indicator bounds, `RatInterval` slack enclosure, and **W1** ($`S_{\mathrm{soft}} = -9/10 < 0`$ vs. $`S_{\mathrm{hard}} = 1/10 \ge 0`$) | `9` (`1` / `8`) |
| **P2** | [`Proofs/SizeCoverageCoupling.lean`](lean/HardConformalCert/Proofs/SizeCoverageCoupling.lean) | **HC03–HC04:** monotone regularity size-coverage coupling, `RatInterval` enclosure & Minkowski sum, and arbitrary-horizon `FinSum` cumulative excess bracketing $`c_1 \sum \delta_t \le \sum \Delta_t \le c_2 \sum \delta_t`$ | `7` (`0` / `7`) |
| **P3** | [`Proofs/PriceTrichotomy.lean`](lean/HardConformalCert/Proofs/PriceTrichotomy.lean) | **HC05–HC08 & W2–W3:** algebraic trichotomy $`6(r-1) < r^2 < r^3`$ at $`T = r^6`$ ($`r \ge 7`$), ratio divergence $`T^{1/2}/T^{1/3} = T^{1/6}`$, rational 3-term & 2-term AM-GM lower bounds ($`\Omega(T^{1/3})`$ and $`\Omega(\sqrt{T})`$) with tightness (**W2** `42 < 64 < 512`; **W3** `12^3 = 1728`, `8^2 = 64`) | `9` (`0` / `9`) |
| **P4** | [`Proofs/AdaptiveScoreTracking.lean`](lean/HardConformalCert/Proofs/AdaptiveScoreTracking.lean) | **HC09:** distribution-free empirical-quantile domination $`\hat{q}_t + \delta_t + \epsilon_t \ge q^* + \delta_t`$, `RatInterval` confidence containment, cumulative $`(1 + 2\kappa)`$ excess cap, and zero-error oracle recovery | `5` (`0` / `5`) |
| **P5** | [`Proofs/Channel1BarrierBridge.lean`](lean/HardConformalCert/Proofs/Channel1BarrierBridge.lean) | **HC10:** exact isomorphism $`S_k = B - W_k \ge 0 \iff W_k \le B`$, Evergreen CBF discrete margin invariance (`ConstellationCore.RatQ.cbf_discrete_margin_preserve`), $`k`$-step forward invariance, and Connectome surface-cap headroom witness | `5` (`1` / `4`) |
| **Root** | [`HardConformalCert.lean`](lean/HardConformalCert.lean) | Zero-axiom `WireJson` LF-hygiene certificates and unified 5-pillar capstone `hardconformalcert_frontier_complete_pack` | `3` (`2` / `1`) |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (hardconformalcert-frontier/)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
uv run --no-project --with pytest pytest tests/ -v -p no:cacheprovider
ruff check --no-cache python/ scripts/ tests/
ty check python/ scripts/
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, Python golden-vector parity checks, and `5/5` independent kernel replays were machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the author of `arXiv:2611.22646`, George Mason University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
