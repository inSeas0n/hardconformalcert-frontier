# Blind Adversarial Deep Review — `HardConformalCert` (`hardconformalcert-frontier`)

## Verdict: `APPROVE`

No blocking soundness, vacuity, tautology, axiom-ceiling, count-mismatch, parity, TCB, or hygiene defects were found across the Lean 4.37.0 proof tower, Python exact-rational engine, read-only Channel-1 audit, deterministic receipts, documentation, or CI pipeline. All independent read-only verification gates pass (`scripts/verify_all.py --strict --skip-lean-build --no-write`, `python/verify_parity.py --strict`, `scripts/trust_audit.py --self-test`, `rc trust-audit boundary`, `rc trust-audit reuse-audit`, `pytest` 14/14, `ruff` 0, `ty` 0, and `SHA256SUMS.txt` 65/65 exact matches).

Several concrete non-blocking hardening/polish items (plus one pre-commit staging note) are listed below.

---

## Blocking Issues

None.

---

## Non-Blocking Suggestions & Pre-Commit Notes

1. **Pre-commit staging note (`SHA256SUMS.txt`):** Ensure `SHA256SUMS.txt` is regenerated and staged before creating the initial local commit so `.github/workflows/ci.yml`'s `sha256sum -c SHA256SUMS.txt` step succeeds on push. *(Addressed in final 2-pass sealing.)*
2. **Fixture comment / tightness intent note in `lean/EmitGoldenVectors.lean` (lines 251–255, vector `hc_068`):** Case 3 (`T = 16, v1 = 1/2, C = 16, delta = 1/2`) satisfies `T^2 * v1 * delta^3 = 16 != 2 * C = 32`, yielding `is_tight = false` and `gap_cubed = 80` (both Lean and Python agree bit-for-bit; 0 parity or soundness impact).
3. **Dynamic Tier-1 transitive import closure in `scripts/trust_audit.py`:** Today `lean/HardConformalCert/Spec/SecuritySpec.lean` imports only `Vendor.ConstellationCoreSingle` (true project-owned closure = `39` LOC = `0.8270%`); future revisions may parse project-owned imports dynamically.
4. **Minor metadata / CLI wording polish:** Updated `README.md` and `llms.txt` to spell out `rc trust-audit reuse-audit`, escaped badge parens `%28r%3D1.0%29` in `README.md`, and added explicit `5,726` vendored canon LOC to `codemeta.json`.
5. **Future Python / CI hardening opportunities:** Strict JSON int-vs-bool type checks in `verify_parity.py` and extra domain guards on helper entrypoints in `hard_conformal.py`.

---

## Detailed Per-Layer Findings

### 1. Tier-1 SecuritySpec (`lean/HardConformalCert/Spec/SecuritySpec.lean`)
- **Pure declarative `Prop`s:** All 8 predicates (`HardBudgetInvariantSpec`, `FullSetClampNecessitySpec`, `SizeCoverageEnvelopeSpec`, `TrichotomySeparationSpec`, `UniformAmGmLowerBoundSpec`, `HindsightAmGmLowerBoundSpec`, `EmpiricalDominationSpec`, `Channel1EvergreenVilleSpec`) are pure declarative `Prop`s built exclusively from `ConstellationCore.{RatQ,LinAlg}` operations. Zero `ite`, zero `if`/`match`, and zero references to Tier-2 solver/model functions.
- **No tautologies or vacuities:** Every predicate is falsifiable and jointly inhabited in its discharging theorems (`BudgetParams`, `RegularityEnvelope`, `EmpiricalStepParams`, `Channel1BridgeState`, and `r >= 7` are all non-empty).
- **Zero orphaned predicates:** All 8 predicates are discharged in `lean/HardConformalCert/Proofs/*.lean`, restated in `lean/Challenge.lean`, and conjoined in `HardConformalCert.hardconformalcert_frontier_complete_pack`.
- **Transitive Tier-1 import closure:** `lean/HardConformalCert/Spec/SecuritySpec.lean` imports only `Vendor.ConstellationCoreSingle` (0 project-owned imports), yielding `39 / 4,716` project-owned code LOC = **`0.8270% <= 5.00%`** (excluding `5,726` LOC of vendored canon; `39 / 10,442 = 0.3735%` full-repo).

### 2. Pure-Init Lean 4.37.0 Proof Tower
- **Mathematical soundness & non-vacuity (`P1`–`P5`):** All five pillars (`HardBudgetEnvelope`, `SizeCoverageCoupling`, `PriceTrichotomy`, `AdaptiveScoreTracking`, `Channel1BarrierBridge`) plus `Core.lean` and witnesses `W1`–`W3` are mathematically sound and non-vacuous, with all modeling boundaries explicitly documented in `docs/TRUSTED_BASE.md`.
- **Capstone docstring-vs-signature parity (`lean/HardConformalCert.lean`):** All 11 conjuncts in `hardconformalcert_frontier_complete_pack` match its 6-item docstring 1:1.
- **Axiom coverage (`lean/VerifyAxioms.lean` & `lean/Challenge.lean`):** Static scan confirms `74` project-owned public theorems (`4 []`, `70 [propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`) audited `74/74` in `VerifyAxioms.lean`. `Challenge.lean` restates `36` faithful anonymous `example`s and pins `37` headline theorems (`4 []`, `33 [propext]`), matching `comparator.json`, `comparator/hardconformal.json`, and `formalization.yaml` (`37/37` exact ordered match).
- **Negative controls (`lean/neg/neg_01..09.lean`):** All 9 lowercase files contain zero literal `sorry`, genuinely invoke Tier-1/Tier-2 symbols or the `#guard_msgs` axiom gate, and fail with `rc = 1`.

### 3. Golden-Vector Emitter, Python Engine & Channel-1 Audit
- **128/128 golden-vector parity:** Live `emit_golden_vectors` output matches `artifacts/golden_vectors.json` byte-for-byte. `python/verify_parity.py --strict` independently recomputes all 128 exact-rational vectors across all 8 balanced families (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) and fails closed on mutations.
- **Red-team & governance tests:** `pytest tests/ -v -p no:cacheprovider` passes `14 / 14` (`RT1`–`RT4` + 10 governance/parity/TCB/Channel-1 tests); `ruff check` and `ty check` report `0` diagnostics.
- **Read-only Channel-1 audit (`scripts/channel1_connectome_hard_conformal_audit.py`):** Disposable `TemporaryDirectory()` SQLite snapshot opened strictly with `?mode=ro` + `PRAGMA query_only = ON`, `external_writes = 0`, `gpu_vram_mib = 0`, and deterministic offline fallback.
- **Deterministic receipts:** Zero volatile timestamps, `generated_utc`, `elapsed_sec`, or `duration_sec` keys appear in any tracked JSON artifact.

### 4. Documentation, Metadata & CI Parity
- **Cross-file metric consistency:** All quantitative counts, Dual-TCB LOCs (`39 + 682 + 1,818 + 2,177 = 4,716` project; `+ 5,726` vendor = `10,442` total), `ConstellationCore v2.0.0` pin (`PIN_VERIFIED`, `44` refs across `6` pillars, `0` duplicates), Channel-1 stats, version (`1.0.0`), and release date (`2026-12-25`) match across all documentation, metadata, SVGs, and JSON receipts.
- **Hygiene & CI parity:** `0` CRLF files, `0` UTF-8 BOMs, `0` workstation path leaks or usernames, `0` forbidden labels, `0` broken relative links, `0` root `lean-toolchain`, and `.github/workflows/ci.yml` flags align 1:1 with verified local execution.
