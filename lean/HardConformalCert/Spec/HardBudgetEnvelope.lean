/-
  HardConformalCert.Spec.HardBudgetEnvelope — Pillar P1 Tier-2 Models & Executable Hard-Clamped Tracker
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HardConformalCert.Core
import HardConformalCert.Spec.SecuritySpec

namespace HardConformalCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.FinSum
open ConstellationCore.RatInterval
open HardConformalCert.Core

/-- Hard pathwise conformal budget parameters `(alpha, B)` with `0 < alpha < 1` and `0 <= B`. -/
structure BudgetParams where
  alpha : RatQ
  B : RatQ
  alpha_pos : RatQ.lt RatQ.zero alpha
  alpha_lt_one : RatQ.lt alpha RatQ.one
  B_nonneg : RatQ.le RatQ.zero B

/-- Pathwise tracker state after `k` rounds: cumulative miscoverage `M`, slack `S`,
    clamp count, and violation count. -/
structure BudgetState where
  k : Nat
  M : RatQ
  S : RatQ
  clamps : Nat
  violations : Nat

/-- Initial budget state at round `k = 0`: `M_0 = 0`, `S_0 = B`. -/
def initBudgetState (p : BudgetParams) : BudgetState :=
  ⟨0, RatQ.zero, p.B, 0, 0⟩

/-- Fail-closed full-set clamp predicate: if `S_{k-1} + alpha < 1`, a miscoverage (`e_k = 1`)
    would strictly breach `S_k >= 0`, so the tracker must output the full label set (`e_k = 0`). -/
def hardClampNeeded (S_prev alpha : RatQ) : Bool :=
  RatQ.bltRat (RatQ.add S_prev alpha) RatQ.one

/-- Exact next-round slack `S_k = S_{k-1} + alpha - e_k`. -/
def nextSlack (S_prev alpha e_k : RatQ) : RatQ :=
  RatQ.sub (RatQ.add S_prev alpha) e_k

/-- Single hard-clamped conformal step preserving `S_k >= 0` pathwise. -/
def hardStep (p : BudgetParams) (st : BudgetState) (rawErr : Bool) : BudgetState :=
  match hardClampNeeded st.S p.alpha with
  | true =>
    let S' := nextSlack st.S p.alpha RatQ.zero
    ⟨st.k + 1, RatQ.add st.M RatQ.zero, S', st.clamps + 1, st.violations⟩
  | false =>
    let e_k := match rawErr with | true => RatQ.one | false => RatQ.zero
    let S' := nextSlack st.S p.alpha e_k
    let v' := match RatQ.bltRat S' RatQ.zero with | true => st.violations + 1 | false => st.violations
    ⟨st.k + 1, RatQ.add st.M e_k, S', st.clamps, v'⟩

/-- Single unclamped soft conformal step (for RT1 / W1 breach demonstration). -/
def softStep (p : BudgetParams) (st : BudgetState) (rawErr : Bool) : BudgetState :=
  let e_k := match rawErr with | true => RatQ.one | false => RatQ.zero
  let S' := nextSlack st.S p.alpha e_k
  let v' := match RatQ.bltRat S' RatQ.zero with | true => st.violations + 1 | false => st.violations
  ⟨st.k + 1, RatQ.add st.M e_k, S', st.clamps, v'⟩

/-- Execute a finite miscoverage sequence under the hard-clamped tracker. -/
def runHardTrace (p : BudgetParams) : BudgetState → List Bool → BudgetState
  | st, [] => st
  | st, b :: bs => runHardTrace p (hardStep p st b) bs

/-- Execute a finite miscoverage sequence under the unclamped soft tracker. -/
def runSoftTrace (p : BudgetParams) : BudgetState → List Bool → BudgetState
  | st, [] => st
  | st, b :: bs => runSoftTrace p (softStep p st b) bs

/-- Exact integer cumulative miscoverage `M_k = sum_{t=0}^{k-1} e_t` via `ConstellationCore.FinSum`. -/
def cumMiscovInt (k : Nat) (e : Fin k → Int) : Int :=
  FinSum.finSum k e

/-- Exact `QInterval` one-step slack envelope `[S_prev + alpha - 1, S_prev + alpha]`. -/
def oneStepSlackInterval (S_prev alpha : RatQ) : QInterval :=
  ⟨RatQ.sub (RatQ.add S_prev alpha) RatQ.one,
   RatQ.add S_prev alpha,
   by
     rw [← hcSub_nonneg_iff_le]
     have h1 : RatQ.eqv
         (RatQ.sub (RatQ.add S_prev alpha) (RatQ.sub (RatQ.add S_prev alpha) RatQ.one))
         RatQ.one := by
       have hs := hcSub_add_cancel_eqv (RatQ.add S_prev alpha) RatQ.one
       have h2 := hcSub_eqv_congr (RatQ.eqv_symm hs)
         (RatQ.eqv_refl (RatQ.sub (RatQ.add S_prev alpha) RatQ.one))
       have h3 := RatQ.eqv_trans h2
         (hcSub_eqv_congr (RatQ.add_comm_eqv _ RatQ.one) (RatQ.eqv_refl _))
       exact RatQ.eqv_trans h3 (hcAdd_sub_cancel_eqv RatQ.one _)
     exact RatQ.le_of_eqv_right (RatQ.eqv_symm h1) (by decide : RatQ.le RatQ.zero RatQ.one)⟩

/-! ### Concrete Witness `W1` (`alpha = 1/10, B = 1/2, k = 4, M_prev = 4/5`) -/

def w1Alpha : RatQ := RatQ.mkQ 1 10
def w1Budget : RatQ := RatQ.mkQ 1 2
def w1MPrev : RatQ := RatQ.mkQ 4 5
def w1SPrev : RatQ := RatQ.sub (RatQ.add (RatQ.mul w1Alpha (RatQ.ofNat 3)) w1Budget) w1MPrev
def w1SSoft : RatQ := nextSlack w1SPrev w1Alpha RatQ.one
def w1SHard : RatQ := nextSlack w1SPrev w1Alpha RatQ.zero
def w1MSoft : RatQ := RatQ.add w1MPrev RatQ.one
def w1MHard : RatQ := RatQ.add w1MPrev RatQ.zero

end HardConformalCert.Spec
