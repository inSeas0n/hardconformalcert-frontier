/-
  Challenge — Palomar Mirror of Headline P1–P5 Theorems, Sharpness Witnesses & Capstone
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every headline theorem is restated as an anonymous `example` and pinned with
  `#guard_msgs (whitespace := lax) in #print axioms` confirming axioms strictly <= {propext}.
-/
import HardConformalCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.FinSum
open ConstellationCore.RatInterval
open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden
open HardConformalCert
open HardConformalCert.Core
open HardConformalCert.Spec
open HardConformalCert.Proofs

/-! ### P1: Hard Pathwise Budget Envelope & Full-Set Clamp Necessity (`HC01`, `HC02`, `W1`) -/

example (p : BudgetParams) (k : Nat) (M_prev S_prev e_k : RatQ)
    (hSprev_def : RatQ.eqv S_prev (RatQ.sub (RatQ.add (RatQ.mul p.alpha (RatQ.ofNat k)) p.B) M_prev))
    (hSprev_nn : RatQ.le RatQ.zero S_prev)
    (he_bin : RatQ.eqv e_k RatQ.zero ∨ RatQ.eqv e_k RatQ.one)
    (hclamp : RatQ.lt (RatQ.add S_prev p.alpha) RatQ.one → RatQ.eqv e_k RatQ.zero) :
    HardBudgetInvariantSpec p.alpha p.B (RatQ.add M_prev e_k) (nextSlack S_prev p.alpha e_k) (k + 1) :=
  hc01_single_step_hard_budget_invariant p k M_prev S_prev e_k hSprev_def hSprev_nn he_bin hclamp

example (p : BudgetParams) (st : BudgetState) (rawErr : Bool)
    (hInv : HardBudgetInvariantSpec p.alpha p.B st.M st.S st.k)
    (hV0 : st.violations = 0) :
    let st' := hardStep p st rawErr
    HardBudgetInvariantSpec p.alpha p.B st'.M st'.S st'.k ∧ st'.violations = 0 :=
  p1_hardStep_preserves_invariant p st rawErr hInv hV0

example (p : BudgetParams) (trace : List Bool) :
    let fin := runHardTrace p (initBudgetState p) trace
    HardBudgetInvariantSpec p.alpha p.B fin.M fin.S fin.k ∧
    fin.violations = 0 ∧ fin.k = trace.length :=
  hc01_inductive_trace_hard_budget_invariant p trace

example (S_prev alpha S_next : RatQ) :
    FullSetClampNecessitySpec S_prev alpha S_next :=
  hc02_full_set_clamp_necessity S_prev alpha S_next

example (alpha B M_prev S_prev : RatQ) (k : Nat)
    (hSprev_def : RatQ.eqv S_prev (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) B) M_prev))
    (hexh : RatQ.lt (RatQ.add S_prev alpha) RatQ.one) :
    RatQ.lt (nextSlack S_prev alpha RatQ.one) RatQ.zero ∧
    RatQ.lt (RatQ.add (RatQ.mul alpha (RatQ.ofNat (k + 1))) B) (RatQ.add M_prev RatQ.one) :=
  hc02_exhaustion_unclamped_breaches_budget alpha B M_prev S_prev k hSprev_def hexh

example (k : Nat) (e : Fin k → Int)
    (h0 : ∀ i : Fin k, (0 : Int) ≤ e i) (h1 : ∀ i : Fin k, e i ≤ 1) :
    (0 : Int) ≤ cumMiscovInt k e ∧ cumMiscovInt k e ≤ (k : Int) :=
  p1_cumMiscovInt_bounds k e h0 h1

example (S_prev alpha e_k : RatQ) (he : RatQ.eqv e_k RatQ.zero ∨ RatQ.eqv e_k RatQ.one) :
    RatInterval.contains (oneStepSlackInterval S_prev alpha) (nextSlack S_prev alpha e_k) :=
  p1_slack_interval_enclosure S_prev alpha e_k he

example :
    RatQ.eqv w1SPrev RatQ.zero ∧
    RatQ.eqv w1SSoft (RatQ.mkQ (-9) 10) ∧
    RatQ.eqv w1SHard (RatQ.mkQ 1 10) ∧
    RatQ.lt w1SSoft RatQ.zero ∧
    RatQ.le RatQ.zero w1SHard ∧
    hardClampNeeded w1SPrev w1Alpha = true ∧
    HardBudgetInvariantSpec w1Alpha w1Budget w1MHard w1SHard 4 :=
  p1_w1_soft_breach_vs_hard_clamp

/-! ### P2: Regularity Size-Coverage Coupling & `FinSum` Bracketing (`HC03`, `HC04`) -/

example (reg : RegularityEnvelope) (d1 d2 ex1 ex2 : RatQ)
    (hd1 : RatQ.le RatQ.zero d1) (hd12 : RatQ.lt d1 d2)
    (h1 : PointwiseRegularity reg d1 ex1) (h2 : PointwiseRegularity reg d2 ex2) :
    RatQ.le RatQ.zero ex1 ∧
    (RatQ.eqv d1 RatQ.zero → RatQ.eqv ex1 RatQ.zero) ∧
    RatQ.lt (RatQ.mul reg.c1 d1) (RatQ.mul reg.c1 d2) ∧
    RatQ.lt RatQ.zero ex2 :=
  hc03_monotone_regularity_coupling reg d1 d2 ex1 ex2 hd1 hd12 h1 h2

example (reg : RegularityEnvelope) (d ex : RatQ) (hd : RatQ.le RatQ.zero d) :
    (PointwiseRegularity reg d ex ↔ RatInterval.contains (excessSizeInterval reg d hd) ex) ∧
    RatQ.le RatQ.zero (RatInterval.width (excessSizeInterval reg d hd)) :=
  hc03_excess_in_qinterval reg d ex hd

example (reg : RegularityEnvelope) (d1 d2 ex1 ex2 : RatQ)
    (h1 : PointwiseRegularity reg d1 ex1) (h2 : PointwiseRegularity reg d2 ex2) :
    RatQ.le (RatQ.mul reg.c1 (RatQ.add d1 d2)) (RatQ.add ex1 ex2) ∧
    RatQ.le (RatQ.add ex1 ex2) (RatQ.mul reg.c2 (RatQ.add d1 d2)) :=
  hc04_two_step_bracketing reg d1 d2 ex1 ex2 h1 h2

example {n : Nat} (reg : RegularityEnvelope) (delta excess : Fin n → RatQ)
    (hpw : ∀ i : Fin n, PointwiseRegularity reg (delta i) (excess i)) :
    SizeCoverageEnvelopeSpec reg.c1 reg.c2 delta excess :=
  hc04_finsum_cumulative_bracketing reg delta excess hpw

example (n : Nat) (c1 c2 : Int) (deltaInt excessInt : Fin n → Int)
    (hpw : ∀ i : Fin n, c1 * deltaInt i ≤ excessInt i ∧ excessInt i ≤ c2 * deltaInt i) :
    c1 * FinSum.finSum n deltaInt ≤ FinSum.finSum n excessInt ∧
    FinSum.finSum n excessInt ≤ c2 * FinSum.finSum n deltaInt :=
  p2_finsum_int_scaled_bracketing n c1 c2 deltaInt excessInt hpw

example (T : Nat) (reg : RegularityEnvelope) (d : RatQ) (excess : Fin T → RatQ)
    (hpw : ∀ i : Fin T, PointwiseRegularity reg d (excess i)) :
    RatQ.le (RatQ.mul reg.c1 (RatQ.mul d (RatQ.ofNat T))) (sumFinRatQ excess) ∧
    RatQ.le (sumFinRatQ excess) (RatQ.mul reg.c2 (RatQ.mul d (RatQ.ofNat T))) :=
  p2_constant_inflation_cumulative_bounds T reg d excess hpw

example (reg : RegularityEnvelope) (d1 d2 ex1 ex2 : RatQ)
    (hd1 : RatQ.le RatQ.zero d1) (hd2 : RatQ.le RatQ.zero d2)
    (h1 : PointwiseRegularity reg d1 ex1) (h2 : PointwiseRegularity reg d2 ex2) :
    RatInterval.contains
      (RatInterval.add (excessSizeInterval reg d1 hd1) (excessSizeInterval reg d2 hd2))
      (RatQ.add ex1 ex2) :=
  p2_excess_interval_minkowski_sum reg d1 d2 ex1 ex2 hd1 hd2 h1 h2

/-! ### P3: 3-Regime Minimax Trichotomy & Rational AM-GM Lower Bounds (`HC05`–`HC08`, `W2`, `W3`) -/

example (r : RatQ) (hr : RatQ.le (RatQ.ofInt 7) r) :
    TrichotomySeparationSpec r :=
  hc05_algebraic_trichotomy_separation r hr

example (r : RatQ) :
    RatQ.eqv (hcCube (uniformScale r)) (hcPow6 r) ∧
    RatQ.eqv (RatQ.sq (hindsightScale r)) (hcPow6 r) :=
  hc05_trichotomy_r6_horizon_roots r

example (u : RatQ) (hu : RatQ.lt RatQ.one u) :
    have hu_pos : RatQ.lt RatQ.zero u := hcLt_trans (by decide : RatQ.lt RatQ.zero RatQ.one) hu
    have hu2_pos : RatQ.lt RatQ.zero (RatQ.sq u) := RatQ.mul_pos hu_pos hu_pos
    RatQ.lt (RatQ.sq u) (hcCube u) ∧
    RatQ.eqv (RatQ.divPos (hcCube u) (RatQ.sq u) hu2_pos) u ∧
    RatQ.lt RatQ.one (RatQ.divPos (hcCube u) (RatQ.sq u) hu2_pos) :=
  hc06_uniform_vs_hindsight_ratio u hu

example (T v1 C delta : RatQ)
    (hT : RatQ.lt RatQ.zero T) (hv1 : RatQ.lt RatQ.zero v1)
    (hC : RatQ.lt RatQ.zero C) (hd : RatQ.lt RatQ.zero delta) :
    UniformAmGmLowerBoundSpec T v1 C (uniformTradeoffCost T v1 C delta hT hd) :=
  hc07_uniform_omega_t_third_lower_bound T v1 C delta hT hv1 hC hd

example (T v1 C delta : RatQ)
    (hT : RatQ.lt RatQ.zero T) (hd : RatQ.lt RatQ.zero delta)
    (hbal : RatQ.eqv
      (RatQ.half (RatQ.mul (RatQ.mul T v1) delta))
      (RatQ.divPos C (RatQ.mul T (RatQ.sq delta)) (RatQ.mul_pos hT (RatQ.mul_pos hd hd)))) :
    RatQ.eqv
      (hcCube (uniformTradeoffCost T v1 C delta hT hd))
      (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.mkQ 27 4) (RatQ.sq v1)) C) T) :=
  hc07_uniform_amgm_tightness_at_balance T v1 C delta hT hd hbal

example (T v1 K delta : RatQ) (hd : RatQ.lt RatQ.zero delta) :
    HindsightAmGmLowerBoundSpec T v1 K (hindsightTradeoffCost T v1 K delta hd) :=
  hc08_hindsight_omega_sqrt_t_lower_bound T v1 K delta hd

example (T v1 K delta : RatQ) (hd : RatQ.lt RatQ.zero delta)
    (hbal : RatQ.eqv (RatQ.mul (RatQ.mul T v1) delta) (RatQ.divPos K delta hd)) :
    RatQ.eqv
      (RatQ.sq (hindsightTradeoffCost T v1 K delta hd))
      (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.ofInt 4) v1) K) T) :=
  hc08_hindsight_amgm_tightness_at_balance T v1 K delta hd hbal

example :
    RatQ.eqv w2LogUpper (RatQ.ofInt 42) ∧
    RatQ.eqv w2TThird (RatQ.ofInt 64) ∧
    RatQ.eqv w2THalf (RatQ.ofInt 512) ∧
    RatQ.eqv w2HorizonT (RatQ.ofInt 262144) ∧
    TrichotomySeparationSpec w2R :=
  p3_w2_trichotomy_r8_witness

example :
    RatQ.eqv w3CostUnif (RatQ.ofInt 12) ∧
    RatQ.eqv (hcCube w3CostUnif) (RatQ.ofInt 1728) ∧
    UniformAmGmLowerBoundSpec w3Tu w3V1 w3Cu w3CostUnif ∧
    RatQ.eqv w3CostHind (RatQ.ofInt 8) ∧
    RatQ.eqv (RatQ.sq w3CostHind) (RatQ.ofInt 64) ∧
    HindsightAmGmLowerBoundSpec w3Th w3V1 w3Kh w3CostHind :=
  p3_w3_amgm_tightness_witness

/-! ### P4: Distribution-Free Adaptive Empirical-Quantile Domination (`HC09`) -/

example (P : EmpiricalStepParams) :
    EmpiricalDominationSpec P.qStar P.qHat P.eps P.dNom P.c2 P.kappa :=
  hc09_empirical_quantile_domination P

example (P : EmpiricalStepParams) :
    RatInterval.contains (empiricalQuantileInterval P.qHat P.eps P.eps_nonneg) P.qStar :=
  p4_qstar_in_empirical_interval P

example (P : EmpiricalStepParams) :
    RatQ.le P.dNom (RatQ.sub (empiricalThreshold P.qHat P.dNom P.eps) P.qStar) ∧
    RatQ.lt RatQ.zero (RatQ.sub (empiricalThreshold P.qHat P.dNom P.eps) P.qStar) :=
  p4_empirical_excess_pos P

example {n : Nat} (c2 kappa : RatQ) (steps : Fin n → EmpiricalStepParams)
    (hc2 : ∀ i : Fin n, (steps i).c2 = c2)
    (hkap : ∀ i : Fin n, (steps i).kappa = kappa) :
    RatQ.le
      (sumFinRatQ (fun i =>
        RatQ.mul c2 (RatQ.sub (empiricalThreshold (steps i).qHat (steps i).dNom (steps i).eps)
                              (steps i).qStar)))
      (RatQ.mul (RatQ.mul c2 (adaptiveOverheadFactor kappa))
                (sumFinRatQ (fun i => (steps i).dNom))) :=
  p4_cumulative_empirical_excess_bound c2 kappa steps hc2 hkap

example (P : EmpiricalStepParams)
    (heps0 : RatQ.eqv P.eps RatQ.zero) (hkap0 : RatQ.eqv P.kappa RatQ.zero) :
    RatQ.eqv (empiricalThreshold P.qHat P.dNom P.eps) (RatQ.add P.qStar P.dNom) ∧
    RatQ.eqv (adaptiveOverheadFactor P.kappa) RatQ.one :=
  p4_zero_error_recovers_oracle P heps0 hkap0

/-! ### P5: Channel-1 Connectome Evergreen CBF & Ville Barrier Bridge (`HC10`) & Hygiene -/

example (alpha B M_k S_k W_k : RatQ) (k : Nat)
    (hS : RatQ.eqv S_k (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) B) M_k))
    (hW : RatQ.eqv W_k (villeExcursion M_k alpha k)) :
    RatQ.eqv S_k (RatQ.sub B W_k) ∧ (RatQ.le RatQ.zero S_k ↔ RatQ.le W_k B) :=
  p5_slack_ville_isomorphism alpha B M_k S_k W_k k hS hW

example (S : Channel1BridgeState) :
    Channel1EvergreenVilleSpec S.h_prev S.h_k S.gamma S.alpha S.B S.M_k S.W_k S.k :=
  hc10_channel1_cbf_ville_bridge S

example (sCap sEffPrev sEffNext gamma : RatQ)
    (hgamma : RatQ.le gamma RatQ.one) (hprev : RatQ.le sEffPrev sCap)
    (hdecay : RatQ.le (RatQ.mul (cbfRetention gamma) (evergreenHeadroom sCap sEffPrev))
                      (evergreenHeadroom sCap sEffNext)) :
    RatQ.le RatQ.zero (evergreenHeadroom sCap sEffNext) ∧ RatQ.le sEffNext sCap :=
  p5_evergreen_surface_cap_safety sCap sEffPrev sEffNext gamma hgamma hprev hdecay

example (gamma : RatQ) (h : Nat → RatQ) (hgamma : RatQ.le gamma RatQ.one)
    (h0 : RatQ.le RatQ.zero (h 0))
    (hstep : ∀ t : Nat, RatQ.le (RatQ.mul (cbfRetention gamma) (h t)) (h (t + 1))) :
    ∀ steps : Nat, RatQ.le RatQ.zero (h steps) :=
  p5_k_step_cbf_forward_invariance gamma h hgamma h0 hstep

example :
    RatQ.lt RatQ.zero connectomeSurfaceCap ∧
    RatQ.eqv (evergreenHeadroom connectomeSurfaceCap (RatQ.ofNat 28)) (RatQ.mkQ 116 3) ∧
    RatQ.lt RatQ.zero (evergreenHeadroom connectomeSurfaceCap (RatQ.ofNat 28)) :=
  p5_connectome_surface_cap_witness

example (cs : List Char) :
    noRawCrLfChars (jsonEscapeChars cs) = true :=
  hardconformalcert_wire_json_lf_hygiene cs

example (rows : List (List Char × List Char × Bool × List Char))
    (h : ∀ r, r ∈ rows → noRawCrLfChars r.2.2.2 = true) :
    noRawCrLfChars (buildGoldenRowsChars rows) = true :=
  hardconformalcert_golden_rows_lf_hygiene rows h

/-! ### Palomar `#print axioms` Pins (37 Headline Theorems, Strictly `<= {propext}`) -/

/-- info: 'HardConformalCert.Proofs.hc01_single_step_hard_budget_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc01_single_step_hard_budget_invariant

/-- info: 'HardConformalCert.Proofs.p1_hardStep_preserves_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p1_hardStep_preserves_invariant

/-- info: 'HardConformalCert.Proofs.hc01_inductive_trace_hard_budget_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc01_inductive_trace_hard_budget_invariant

/-- info: 'HardConformalCert.Proofs.hc02_full_set_clamp_necessity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc02_full_set_clamp_necessity

/-- info: 'HardConformalCert.Proofs.hc02_exhaustion_unclamped_breaches_budget' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc02_exhaustion_unclamped_breaches_budget

/-- info: 'HardConformalCert.Proofs.p1_cumMiscovInt_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p1_cumMiscovInt_bounds

/-- info: 'HardConformalCert.Proofs.p1_slack_interval_enclosure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p1_slack_interval_enclosure

/-- info: 'HardConformalCert.Proofs.p1_w1_soft_breach_vs_hard_clamp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p1_w1_soft_breach_vs_hard_clamp

/-- info: 'HardConformalCert.Proofs.hc03_monotone_regularity_coupling' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc03_monotone_regularity_coupling

/-- info: 'HardConformalCert.Proofs.hc03_excess_in_qinterval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc03_excess_in_qinterval

/-- info: 'HardConformalCert.Proofs.hc04_two_step_bracketing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc04_two_step_bracketing

/-- info: 'HardConformalCert.Proofs.hc04_finsum_cumulative_bracketing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc04_finsum_cumulative_bracketing

/-- info: 'HardConformalCert.Proofs.p2_finsum_int_scaled_bracketing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p2_finsum_int_scaled_bracketing

/-- info: 'HardConformalCert.Proofs.p2_constant_inflation_cumulative_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p2_constant_inflation_cumulative_bounds

/-- info: 'HardConformalCert.Proofs.p2_excess_interval_minkowski_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p2_excess_interval_minkowski_sum

/-- info: 'HardConformalCert.Proofs.hc05_algebraic_trichotomy_separation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc05_algebraic_trichotomy_separation

/-- info: 'HardConformalCert.Proofs.hc05_trichotomy_r6_horizon_roots' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc05_trichotomy_r6_horizon_roots

/-- info: 'HardConformalCert.Proofs.hc06_uniform_vs_hindsight_ratio' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc06_uniform_vs_hindsight_ratio

/-- info: 'HardConformalCert.Proofs.hc07_uniform_omega_t_third_lower_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc07_uniform_omega_t_third_lower_bound

/-- info: 'HardConformalCert.Proofs.hc07_uniform_amgm_tightness_at_balance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc07_uniform_amgm_tightness_at_balance

/-- info: 'HardConformalCert.Proofs.hc08_hindsight_omega_sqrt_t_lower_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc08_hindsight_omega_sqrt_t_lower_bound

/-- info: 'HardConformalCert.Proofs.hc08_hindsight_amgm_tightness_at_balance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc08_hindsight_amgm_tightness_at_balance

/-- info: 'HardConformalCert.Proofs.p3_w2_trichotomy_r8_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p3_w2_trichotomy_r8_witness

/-- info: 'HardConformalCert.Proofs.p3_w3_amgm_tightness_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p3_w3_amgm_tightness_witness

/-- info: 'HardConformalCert.Proofs.hc09_empirical_quantile_domination' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc09_empirical_quantile_domination

/-- info: 'HardConformalCert.Proofs.p4_qstar_in_empirical_interval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p4_qstar_in_empirical_interval

/-- info: 'HardConformalCert.Proofs.p4_empirical_excess_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p4_empirical_excess_pos

/-- info: 'HardConformalCert.Proofs.p4_cumulative_empirical_excess_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p4_cumulative_empirical_excess_bound

/-- info: 'HardConformalCert.Proofs.p4_zero_error_recovers_oracle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p4_zero_error_recovers_oracle

/-- info: 'HardConformalCert.Proofs.p5_slack_ville_isomorphism' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p5_slack_ville_isomorphism

/-- info: 'HardConformalCert.Proofs.hc10_channel1_cbf_ville_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.hc10_channel1_cbf_ville_bridge

/-- info: 'HardConformalCert.Proofs.p5_evergreen_surface_cap_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p5_evergreen_surface_cap_safety

/-- info: 'HardConformalCert.Proofs.p5_k_step_cbf_forward_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p5_k_step_cbf_forward_invariance

/-- info: 'HardConformalCert.Proofs.p5_connectome_surface_cap_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.Proofs.p5_connectome_surface_cap_witness

/-- info: 'HardConformalCert.hardconformalcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.hardconformalcert_wire_json_lf_hygiene

/-- info: 'HardConformalCert.hardconformalcert_golden_rows_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.hardconformalcert_golden_rows_lf_hygiene

/-- info: 'HardConformalCert.hardconformalcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HardConformalCert.hardconformalcert_frontier_complete_pack
