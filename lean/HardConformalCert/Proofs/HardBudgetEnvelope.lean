/-
  HardConformalCert.Proofs.HardBudgetEnvelope — Pillar P1 Proofs (HC01, HC02, W1, Inductive Trace)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import HardConformalCert.Spec.HardBudgetEnvelope

namespace HardConformalCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.FinSum
open ConstellationCore.RatInterval
open HardConformalCert.Core
open HardConformalCert.Spec

private theorem le_of_bltRat_false {a b : RatQ} (h : RatQ.bltRat a b = false) :
    RatQ.le b a := by
  cases Int.decLe (b.num * (a.den : Int)) (a.num * (b.den : Int)) with
  | isTrue hle => exact hle
  | isFalse hnot =>
    have hlt : RatQ.lt a b := Int.not_le.mp hnot
    have ht : RatQ.bltRat a b = true := (RatQ.bltRat_iff a b).mpr hlt
    exact Bool.noConfusion (h.symm.trans ht)

private theorem bltRat_false_of_le {a b : RatQ} (h : RatQ.le b a) :
    RatQ.bltRat a b = false := by
  cases hb : RatQ.bltRat a b with
  | false => rfl
  | true =>
    have hlt : RatQ.lt a b := (RatQ.bltRat_iff a b).mp hb
    exact False.elim (Int.not_lt_of_ge h hlt)

/-- Exact algebraic step identity linking `alpha*(k+1) + B - (M + e)` to
    `nextSlack (alpha*k + B - M) alpha e`. -/
theorem p1_slack_step_algebra (alpha B M e : RatQ) (k : Nat) :
    RatQ.eqv
      (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat (k + 1))) B) (RatQ.add M e))
      (nextSlack (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) B) M) alpha e) := by
  unfold nextSlack
  have hsucc : RatQ.eqv (RatQ.mul alpha (RatQ.ofNat (k + 1)))
                        (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) alpha) :=
    RatQ.eqv_trans
      (RatQ.mul_eqv_congr (RatQ.eqv_refl alpha) (hcOfNat_succ_eqv k))
      (RatQ.eqv_trans (RatQ.mul_add_eqv alpha (RatQ.ofNat k) RatQ.one)
        (RatQ.add_eqv_congr (RatQ.eqv_refl _) (RatQ.mul_one_eqv alpha)))
  -- LHS ≈ ((alpha*k + alpha) + B) + (-(M + e))
  -- RHS ≈ ((alpha*k + B) + (-M) + alpha) + (-e)
  have hneg_add : RatQ.eqv (RatQ.neg (RatQ.add M e)) (RatQ.add (RatQ.neg M) (RatQ.neg e)) := by
    show (-(M.num * (e.den : Int) + e.num * (M.den : Int))) * ((M.den * e.den : Nat) : Int) =
         ((-M.num) * (e.den : Int) + (-e.num) * (M.den : Int)) * ((M.den * e.den : Nat) : Int)
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
  let ak : RatQ := RatQ.mul alpha (RatQ.ofNat k)
  -- Step 1: ((ak + alpha) + B) ≈ ((ak + B) + alpha)
  have hswap1 : RatQ.eqv (RatQ.add (RatQ.add ak alpha) B) (RatQ.add (RatQ.add ak B) alpha) :=
    RatQ.eqv_trans (RatQ.add_assoc_eqv ak alpha B)
      (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl ak) (RatQ.add_comm_eqv alpha B))
        (RatQ.eqv_symm (RatQ.add_assoc_eqv ak B alpha)))
  -- Step 2: (((ak + B) + alpha) + (-M + -e)) ≈ ((((ak + B) + -M) + alpha) + -e)
  have h1 : RatQ.eqv
      (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat (k + 1))) B) (RatQ.add M e))
      (RatQ.add (RatQ.add (RatQ.add ak B) alpha) (RatQ.add (RatQ.neg M) (RatQ.neg e))) :=
    RatQ.add_eqv_congr
      (RatQ.eqv_trans (RatQ.add_eqv_congr hsucc (RatQ.eqv_refl B)) hswap1)
      hneg_add
  have h2 : RatQ.eqv
      (RatQ.add (RatQ.add (RatQ.add ak B) alpha) (RatQ.add (RatQ.neg M) (RatQ.neg e)))
      (RatQ.add (RatQ.add (RatQ.add (RatQ.add ak B) alpha) (RatQ.neg M)) (RatQ.neg e)) :=
    RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.add (RatQ.add ak B) alpha) (RatQ.neg M) (RatQ.neg e))
  have hswap2 : RatQ.eqv
      (RatQ.add (RatQ.add (RatQ.add ak B) alpha) (RatQ.neg M))
      (RatQ.add (RatQ.add (RatQ.add ak B) (RatQ.neg M)) alpha) :=
    RatQ.eqv_trans (RatQ.add_assoc_eqv (RatQ.add ak B) alpha (RatQ.neg M))
      (RatQ.eqv_trans
        (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.add ak B)) (RatQ.add_comm_eqv alpha (RatQ.neg M)))
        (RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.add ak B) (RatQ.neg M) alpha)))
  have h3 : RatQ.eqv
      (RatQ.add (RatQ.add (RatQ.add (RatQ.add ak B) alpha) (RatQ.neg M)) (RatQ.neg e))
      (RatQ.add (RatQ.add (RatQ.add (RatQ.add ak B) (RatQ.neg M)) alpha) (RatQ.neg e)) :=
    RatQ.add_eqv_congr hswap2 (RatQ.eqv_refl (RatQ.neg e))
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

/-- P1 (`HC01`): Single-step hard pathwise coverage budget preservation.
    Whenever `S_{k-1} >= 0` and full-set clamping enforces `S_{k-1} + alpha < 1 -> e_k = 0`,
    the next state satisfies `S_k >= 0`, `S_k = alpha * (k+1) + B - M_k`, and `M_k <= alpha * (k+1) + B`. -/
theorem hc01_single_step_hard_budget_invariant
    (p : BudgetParams) (k : Nat) (M_prev S_prev e_k : RatQ)
    (hSprev_def : RatQ.eqv S_prev (RatQ.sub (RatQ.add (RatQ.mul p.alpha (RatQ.ofNat k)) p.B) M_prev))
    (hSprev_nn : RatQ.le RatQ.zero S_prev)
    (he_bin : RatQ.eqv e_k RatQ.zero ∨ RatQ.eqv e_k RatQ.one)
    (hclamp : RatQ.lt (RatQ.add S_prev p.alpha) RatQ.one → RatQ.eqv e_k RatQ.zero) :
    let M_k := RatQ.add M_prev e_k
    let S_k := nextSlack S_prev p.alpha e_k
    HardBudgetInvariantSpec p.alpha p.B M_k S_k (k + 1) := by
  have hSk_eq : RatQ.eqv (nextSlack S_prev p.alpha e_k)
      (RatQ.sub (RatQ.add (RatQ.mul p.alpha (RatQ.ofNat (k + 1))) p.B) (RatQ.add M_prev e_k)) :=
    RatQ.eqv_trans
      (hcSub_eqv_congr (RatQ.add_eqv_congr hSprev_def (RatQ.eqv_refl p.alpha)) (RatQ.eqv_refl e_k))
      (RatQ.eqv_symm (p1_slack_step_algebra p.alpha p.B M_prev e_k k))
  have hSk_nn : RatQ.le RatQ.zero (nextSlack S_prev p.alpha e_k) := by
    cases hcl : hardClampNeeded S_prev p.alpha with
    | true =>
      have hlt : RatQ.lt (RatQ.add S_prev p.alpha) RatQ.one := (RatQ.bltRat_iff _ _).mp hcl
      have he0 : RatQ.eqv e_k RatQ.zero := hclamp hlt
      have hsum_nn : RatQ.le RatQ.zero (RatQ.add S_prev p.alpha) := by
        have hadd := RatQ.add_le_add hSprev_nn (RatQ.le_of_lt p.alpha_pos)
        exact RatQ.le_of_eqv_left (RatQ.add_zero_eqv RatQ.zero) hadd
      have hsub_eq : RatQ.eqv (nextSlack S_prev p.alpha e_k) (RatQ.add S_prev p.alpha) :=
        RatQ.eqv_trans
          (hcSub_eqv_congr (RatQ.eqv_refl (RatQ.add S_prev p.alpha)) he0)
          (RatQ.add_zero_eqv (RatQ.add S_prev p.alpha))
      exact RatQ.le_of_eqv_right (RatQ.eqv_symm hsub_eq) hsum_nn
    | false =>
      have hge1 : RatQ.le RatQ.one (RatQ.add S_prev p.alpha) := le_of_bltRat_false hcl
      cases he_bin with
      | inl he0 =>
        have hsum_nn : RatQ.le RatQ.zero (RatQ.add S_prev p.alpha) :=
          RatQ.le_trans (by decide : RatQ.le RatQ.zero RatQ.one) hge1
        have hsub_eq : RatQ.eqv (nextSlack S_prev p.alpha e_k) (RatQ.add S_prev p.alpha) :=
          RatQ.eqv_trans
            (hcSub_eqv_congr (RatQ.eqv_refl (RatQ.add S_prev p.alpha)) he0)
            (RatQ.add_zero_eqv (RatQ.add S_prev p.alpha))
        exact RatQ.le_of_eqv_right (RatQ.eqv_symm hsub_eq) hsum_nn
      | inr he1 =>
        have h1 : RatQ.le RatQ.zero (RatQ.sub (RatQ.add S_prev p.alpha) RatQ.one) :=
          (hcSub_nonneg_iff_le RatQ.one (RatQ.add S_prev p.alpha)).mpr hge1
        have heq : RatQ.eqv (RatQ.sub (RatQ.add S_prev p.alpha) RatQ.one)
                            (nextSlack S_prev p.alpha e_k) :=
          hcSub_eqv_congr (RatQ.eqv_refl (RatQ.add S_prev p.alpha)) (RatQ.eqv_symm he1)
        exact RatQ.le_of_eqv_right heq h1
  have hMk_le : RatQ.le (RatQ.add M_prev e_k)
      (RatQ.add (RatQ.mul p.alpha (RatQ.ofNat (k + 1))) p.B) :=
    (hcSub_nonneg_iff_le _ _).mp (RatQ.le_of_eqv_right hSk_eq hSk_nn)
  exact ⟨hSk_nn, hSk_eq, hMk_le⟩

/-- Executable `hardStep` preserves `HardBudgetInvariantSpec` and `violations = 0`. -/
theorem p1_hardStep_preserves_invariant
    (p : BudgetParams) (st : BudgetState) (rawErr : Bool)
    (hInv : HardBudgetInvariantSpec p.alpha p.B st.M st.S st.k)
    (hV0 : st.violations = 0) :
    let st' := hardStep p st rawErr
    HardBudgetInvariantSpec p.alpha p.B st'.M st'.S st'.k ∧ st'.violations = 0 := by
  unfold hardStep
  cases hcl : hardClampNeeded st.S p.alpha with
  | true =>
    have hstep := hc01_single_step_hard_budget_invariant p st.k st.M st.S RatQ.zero
      hInv.2.1 hInv.1 (Or.inl (RatQ.eqv_refl RatQ.zero)) (fun _ => RatQ.eqv_refl RatQ.zero)
    exact ⟨hstep, hV0⟩
  | false =>
    cases rawErr with
    | false =>
      have hstep := hc01_single_step_hard_budget_invariant p st.k st.M st.S RatQ.zero
        hInv.2.1 hInv.1 (Or.inl (RatQ.eqv_refl RatQ.zero)) (fun _ => RatQ.eqv_refl RatQ.zero)
      have hno : RatQ.bltRat (nextSlack st.S p.alpha RatQ.zero) RatQ.zero = false :=
        bltRat_false_of_le hstep.1
      show HardBudgetInvariantSpec p.alpha p.B (RatQ.add st.M RatQ.zero)
             (nextSlack st.S p.alpha RatQ.zero) (st.k + 1) ∧
           (match RatQ.bltRat (nextSlack st.S p.alpha RatQ.zero) RatQ.zero with
            | true => st.violations + 1 | false => st.violations) = 0
      rw [hno]
      exact ⟨hstep, hV0⟩
    | true =>
      have hnotlt : ¬ RatQ.lt (RatQ.add st.S p.alpha) RatQ.one := by
        intro hlt
        have ht : hardClampNeeded st.S p.alpha = true := (RatQ.bltRat_iff _ _).mpr hlt
        exact Bool.noConfusion (hcl.symm.trans ht)
      have hstep := hc01_single_step_hard_budget_invariant p st.k st.M st.S RatQ.one
        hInv.2.1 hInv.1 (Or.inr (RatQ.eqv_refl RatQ.one))
        (fun hlt => False.elim (hnotlt hlt))
      have hno : RatQ.bltRat (nextSlack st.S p.alpha RatQ.one) RatQ.zero = false :=
        bltRat_false_of_le hstep.1
      show HardBudgetInvariantSpec p.alpha p.B (RatQ.add st.M RatQ.one)
             (nextSlack st.S p.alpha RatQ.one) (st.k + 1) ∧
           (match RatQ.bltRat (nextSlack st.S p.alpha RatQ.one) RatQ.zero with
            | true => st.violations + 1 | false => st.violations) = 0
      rw [hno]
      exact ⟨hstep, hV0⟩

private theorem initBudgetState_invariant (p : BudgetParams) :
    HardBudgetInvariantSpec p.alpha p.B (initBudgetState p).M (initBudgetState p).S
      (initBudgetState p).k ∧
    (initBudgetState p).violations = 0 := by
  have hmul0 : RatQ.eqv (RatQ.mul p.alpha (RatQ.ofNat 0)) RatQ.zero := hcMul_zero_eqv p.alpha
  have haddB : RatQ.eqv (RatQ.add (RatQ.mul p.alpha (RatQ.ofNat 0)) p.B) p.B :=
    RatQ.eqv_trans (RatQ.add_eqv_congr hmul0 (RatQ.eqv_refl p.B)) (RatQ.zero_add_eqv p.B)
  have hsub0 : RatQ.eqv (RatQ.sub (RatQ.add (RatQ.mul p.alpha (RatQ.ofNat 0)) p.B) RatQ.zero) p.B :=
    RatQ.eqv_trans (RatQ.add_zero_eqv _) haddB
  have hMle : RatQ.le RatQ.zero (RatQ.add (RatQ.mul p.alpha (RatQ.ofNat 0)) p.B) :=
    RatQ.le_of_eqv_right (RatQ.eqv_symm haddB) p.B_nonneg
  exact ⟨⟨p.B_nonneg, RatQ.eqv_symm hsub0, hMle⟩, rfl⟩

private theorem runHardTrace_preserves (p : BudgetParams) (trace : List Bool) :
    ∀ st : BudgetState,
      HardBudgetInvariantSpec p.alpha p.B st.M st.S st.k →
      st.violations = 0 →
      let fin := runHardTrace p st trace
      HardBudgetInvariantSpec p.alpha p.B fin.M fin.S fin.k ∧
      fin.violations = 0 ∧
      fin.k = st.k + trace.length := by
  induction trace with
  | nil =>
    intro st hInv hV0
    exact ⟨hInv, hV0, (Nat.add_zero st.k).symm⟩
  | cons b bs ih =>
    intro st hInv hV0
    have hstep := p1_hardStep_preserves_invariant p st b hInv hV0
    have hrec := ih (hardStep p st b) hstep.1 hstep.2
    have hk : (hardStep p st b).k = st.k + 1 := by
      unfold hardStep
      cases hardClampNeeded st.S p.alpha <;> rfl
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    show (runHardTrace p (hardStep p st b) bs).k = st.k + (bs.length + 1)
    rw [hrec.2.2, hk, Nat.add_assoc, Nat.add_comm 1 bs.length]

/-- P1 (`HC01` Inductive): For ANY finite miscoverage trace `trace : List Bool`,
    the hard-clamped tracker preserves `HardBudgetInvariantSpec` with `0` violations. -/
theorem hc01_inductive_trace_hard_budget_invariant (p : BudgetParams) (trace : List Bool) :
    let fin := runHardTrace p (initBudgetState p) trace
    HardBudgetInvariantSpec p.alpha p.B fin.M fin.S fin.k ∧
    fin.violations = 0 ∧
    fin.k = trace.length := by
  have h0 := initBudgetState_invariant p
  have h := runHardTrace_preserves p trace (initBudgetState p) h0.1 h0.2
  refine ⟨h.1, h.2.1, ?_⟩
  have hz : (initBudgetState p).k + trace.length = trace.length := Nat.zero_add trace.length
  rw [← hz]
  exact h.2.2

/-- P1 (`HC02`): Full-set clamping necessity under budget exhaustion (`FullSetClampNecessitySpec`). -/
theorem hc02_full_set_clamp_necessity (S_prev alpha S_next : RatQ) :
    FullSetClampNecessitySpec S_prev alpha S_next := by
  intro hlt heq
  have hneg : RatQ.lt (RatQ.sub (RatQ.add S_prev alpha) RatQ.one) RatQ.zero :=
    (hcSub_lt_zero_iff_lt (RatQ.add S_prev alpha) RatQ.one).mpr hlt
  exact hcLt_of_eqv_left (RatQ.eqv_symm heq) hneg

/-- P1 (`HC02` Budget Breach Corollary): Whenever `S_prev + alpha < 1` and `e_k = 1`,
    both `S_k < 0` and `alpha * (k + 1) + B < M_k` hold strictly. -/
theorem hc02_exhaustion_unclamped_breaches_budget
    (alpha B M_prev S_prev : RatQ) (k : Nat)
    (hSprev_def : RatQ.eqv S_prev (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) B) M_prev))
    (hexh : RatQ.lt (RatQ.add S_prev alpha) RatQ.one) :
    let M_k := RatQ.add M_prev RatQ.one
    let S_k := nextSlack S_prev alpha RatQ.one
    RatQ.lt S_k RatQ.zero ∧
    RatQ.lt (RatQ.add (RatQ.mul alpha (RatQ.ofNat (k + 1))) B) M_k := by
  have hSneg : RatQ.lt (nextSlack S_prev alpha RatQ.one) RatQ.zero :=
    hc02_full_set_clamp_necessity S_prev alpha (nextSlack S_prev alpha RatQ.one) hexh
      (RatQ.eqv_refl _)
  have hSk_eq : RatQ.eqv (nextSlack S_prev alpha RatQ.one)
      (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat (k + 1))) B) (RatQ.add M_prev RatQ.one)) :=
    RatQ.eqv_trans
      (hcSub_eqv_congr (RatQ.add_eqv_congr hSprev_def (RatQ.eqv_refl alpha)) (RatQ.eqv_refl RatQ.one))
      (RatQ.eqv_symm (p1_slack_step_algebra alpha B M_prev RatQ.one k))
  have hSubNeg : RatQ.lt
      (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat (k + 1))) B) (RatQ.add M_prev RatQ.one))
      RatQ.zero :=
    hcLt_of_eqv_left hSk_eq hSneg
  exact ⟨hSneg, (hcSub_lt_zero_iff_lt _ _).mp hSubNeg⟩

/-- P1 (`FinSum` Integer Miscoverage Bounds): For binary indicators `e_t in [0, 1]`,
    `0 <= cumMiscovInt k e <= k` via `ConstellationCore.FinSum`. -/
theorem p1_cumMiscovInt_bounds (k : Nat) (e : Fin k → Int)
    (h0 : ∀ i : Fin k, (0 : Int) ≤ e i) (h1 : ∀ i : Fin k, e i ≤ 1) :
    (0 : Int) ≤ cumMiscovInt k e ∧ cumMiscovInt k e ≤ (k : Int) := by
  unfold cumMiscovInt
  have hlo : (0 : Int) ≤ FinSum.finSum k e := FinSum.finSum_nonneg h0
  have hhi0 : FinSum.finSum k e ≤ (1 : Int) * (k : Int) := FinSum.finSum_le_mul_card h1
  rw [Int.one_mul] at hhi0
  exact ⟨hlo, hhi0⟩

/-- P1 (`RatInterval` Envelope): Single-step slack for binary `e_k in {0, 1}` is contained in
    `oneStepSlackInterval S_prev alpha = [S_prev + alpha - 1, S_prev + alpha]`. -/
theorem p1_slack_interval_enclosure (S_prev alpha e_k : RatQ)
    (he : RatQ.eqv e_k RatQ.zero ∨ RatQ.eqv e_k RatQ.one) :
    RatInterval.contains (oneStepSlackInterval S_prev alpha) (nextSlack S_prev alpha e_k) := by
  unfold RatInterval.contains oneStepSlackInterval nextSlack
  cases he with
  | inl he0 =>
    have hEq : RatQ.eqv (RatQ.sub (RatQ.add S_prev alpha) e_k) (RatQ.add S_prev alpha) :=
      RatQ.eqv_trans
        (hcSub_eqv_congr (RatQ.eqv_refl _) he0)
        (RatQ.add_zero_eqv (RatQ.add S_prev alpha))
    exact ⟨RatQ.le_of_eqv_right (RatQ.eqv_symm hEq) (oneStepSlackInterval S_prev alpha).valid,
           RatQ.le_of_eqv hEq⟩
  | inr he1 =>
    have hEq : RatQ.eqv (RatQ.sub (RatQ.add S_prev alpha) e_k)
                        (RatQ.sub (RatQ.add S_prev alpha) RatQ.one) :=
      hcSub_eqv_congr (RatQ.eqv_refl _) he1
    exact ⟨RatQ.le_of_eqv (RatQ.eqv_symm hEq),
           RatQ.le_of_eqv_left (RatQ.eqv_symm hEq) (oneStepSlackInterval S_prev alpha).valid⟩

/-- P1 (`W1` Separation Witness): Unclamped soft conformal yields `S_soft = -9/10 < 0`
    while hard-clamped conformal preserves `S_hard = 1/10 >= 0` and `HardBudgetInvariantSpec`. -/
theorem p1_w1_soft_breach_vs_hard_clamp :
    RatQ.eqv w1SPrev RatQ.zero ∧
    RatQ.eqv w1SSoft (RatQ.mkQ (-9) 10) ∧
    RatQ.eqv w1SHard (RatQ.mkQ 1 10) ∧
    RatQ.lt w1SSoft RatQ.zero ∧
    RatQ.le RatQ.zero w1SHard ∧
    hardClampNeeded w1SPrev w1Alpha = true ∧
    HardBudgetInvariantSpec w1Alpha w1Budget w1MHard w1SHard 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, ?_⟩
  exact ⟨by decide, by decide, by decide⟩

end HardConformalCert.Proofs
