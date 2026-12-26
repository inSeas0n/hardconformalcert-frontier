/-
  HardConformalCert — Root Module & Unified 5-Pillar Frontier Capstone (`arXiv:2611.22646`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HardConformalCert.Core
import HardConformalCert.Spec.SecuritySpec
import HardConformalCert.Spec.HardBudgetEnvelope
import HardConformalCert.Spec.SizeCoverageCoupling
import HardConformalCert.Spec.PriceTrichotomy
import HardConformalCert.Spec.AdaptiveScoreTracking
import HardConformalCert.Spec.Channel1BarrierBridge
import HardConformalCert.Proofs.HardBudgetEnvelope
import HardConformalCert.Proofs.SizeCoverageCoupling
import HardConformalCert.Proofs.PriceTrichotomy
import HardConformalCert.Proofs.AdaptiveScoreTracking
import HardConformalCert.Proofs.Channel1BarrierBridge

namespace HardConformalCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden
open HardConformalCert.Core
open HardConformalCert.Spec
open HardConformalCert.Proofs

/-- Zero-axiom (`[]`) `ConstellationCore.WireJson` LF-hygiene certificate guaranteeing
    emitted JSON golden-vector strings contain zero raw CR/LF bytes. -/
theorem hardconformalcert_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (jsonEscapeChars cs) = true :=
  jsonEscapeChars_noRawCrLf cs

/-- Zero-axiom (`[]`) `ConstellationCore.WireJson.Golden` array-level LF-hygiene certificate. -/
theorem hardconformalcert_golden_rows_lf_hygiene
    (rows : List (List Char × List Char × Bool × List Char))
    (h : ∀ r, r ∈ rows → noRawCrLfChars r.2.2.2 = true) :
    noRawCrLfChars (buildGoldenRowsChars rows) = true :=
  buildGoldenRowsChars_noRawCrLf rows h

/-- Unified 5-Pillar Capstone (`P1`–`P5`, `W1`–`W3`, and `WireJson` LF hygiene):
    Conjoins:
    1. `P1`: Inductive hard-budget preservation (`hc01_inductive_trace_hard_budget_invariant`) and
       full-set clamping necessity (`hc02_full_set_clamp_necessity`), plus concrete witness `W1`.
    2. `P2`: Regularity size-coverage `FinSum` bracketing (`hc04_finsum_cumulative_bracketing`).
    3. `P3`: Algebraic trichotomy separation (`hc05_algebraic_trichotomy_separation`), uniform
       3-term AM-GM `Omega(T^{1/3})` lower bound (`hc07_uniform_omega_t_third_lower_bound`),
       hindsight 2-term AM-GM `Omega(sqrt(T))` lower bound (`hc08_hindsight_omega_sqrt_t_lower_bound`),
       plus concrete witnesses `W2` and `W3`.
    4. `P4`: Distribution-free adaptive empirical-quantile domination
       (`hc09_empirical_quantile_domination`).
    5. `P5`: Channel-1 Connectome Evergreen CBF & Ville barrier bridge
       (`hc10_channel1_cbf_ville_bridge`).
    6. `WireJson` LF-hygiene (`hardconformalcert_wire_json_lf_hygiene`). -/
theorem hardconformalcert_frontier_complete_pack :
    (∀ (p : BudgetParams) (trace : List Bool),
      let fin := runHardTrace p (initBudgetState p) trace
      HardBudgetInvariantSpec p.alpha p.B fin.M fin.S fin.k ∧
      fin.violations = 0 ∧ fin.k = trace.length) ∧
    (∀ S_prev alpha S_next : RatQ, FullSetClampNecessitySpec S_prev alpha S_next) ∧
    (RatQ.lt w1SSoft RatQ.zero ∧ RatQ.le RatQ.zero w1SHard ∧
      HardBudgetInvariantSpec w1Alpha w1Budget w1MHard w1SHard 4) ∧
    (∀ (n : Nat) (reg : RegularityEnvelope) (delta excess : Fin n → RatQ),
      (∀ i : Fin n, PointwiseRegularity reg (delta i) (excess i)) →
      SizeCoverageEnvelopeSpec reg.c1 reg.c2 delta excess) ∧
    (∀ r : RatQ, RatQ.le (RatQ.ofInt 7) r → TrichotomySeparationSpec r) ∧
    (∀ (T v1 C delta : RatQ) (hT : RatQ.lt RatQ.zero T),
      RatQ.lt RatQ.zero v1 → RatQ.lt RatQ.zero C → ∀ (hd : RatQ.lt RatQ.zero delta),
      UniformAmGmLowerBoundSpec T v1 C (uniformTradeoffCost T v1 C delta hT hd)) ∧
    (∀ (T v1 K delta : RatQ) (hd : RatQ.lt RatQ.zero delta),
      HindsightAmGmLowerBoundSpec T v1 K (hindsightTradeoffCost T v1 K delta hd)) ∧
    (TrichotomySeparationSpec w2R ∧
      UniformAmGmLowerBoundSpec w3Tu w3V1 w3Cu w3CostUnif ∧
      HindsightAmGmLowerBoundSpec w3Th w3V1 w3Kh w3CostHind) ∧
    (∀ P : EmpiricalStepParams,
      EmpiricalDominationSpec P.qStar P.qHat P.eps P.dNom P.c2 P.kappa) ∧
    (∀ S : Channel1BridgeState,
      Channel1EvergreenVilleSpec S.h_prev S.h_k S.gamma S.alpha S.B S.M_k S.W_k S.k) ∧
    (∀ cs : List Char, noRawCrLfChars (jsonEscapeChars cs) = true) :=
  ⟨fun p trace => hc01_inductive_trace_hard_budget_invariant p trace,
   fun S_prev alpha S_next => hc02_full_set_clamp_necessity S_prev alpha S_next,
   ⟨p1_w1_soft_breach_vs_hard_clamp.2.2.2.1,
    p1_w1_soft_breach_vs_hard_clamp.2.2.2.2.1,
    p1_w1_soft_breach_vs_hard_clamp.2.2.2.2.2.2⟩,
   fun _ reg delta excess hpw => hc04_finsum_cumulative_bracketing reg delta excess hpw,
   fun r hr => hc05_algebraic_trichotomy_separation r hr,
   fun T v1 C delta hT hv1 hC hd => hc07_uniform_omega_t_third_lower_bound T v1 C delta hT hv1 hC hd,
   fun T v1 K delta hd => hc08_hindsight_omega_sqrt_t_lower_bound T v1 K delta hd,
   ⟨p3_w2_trichotomy_r8_witness.2.2.2.2,
    p3_w3_amgm_tightness_witness.2.2.1,
    p3_w3_amgm_tightness_witness.2.2.2.2.2⟩,
   fun P => hc09_empirical_quantile_domination P,
   fun S => hc10_channel1_cbf_ville_bridge S,
   fun cs => hardconformalcert_wire_json_lf_hygiene cs⟩

end HardConformalCert
