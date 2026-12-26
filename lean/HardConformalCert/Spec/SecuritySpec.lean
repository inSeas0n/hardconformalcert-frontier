/-
  HardConformalCert.Spec.SecuritySpec — Tier-1 Normative Declarative Specification
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Strictly <= 5.0% of project-owned LOC (ConstellationCoreSingle.lean excluded from denominator).
  All predicates are pure declarative propositions over ConstellationCore.{RatQ,LinAlg,FinSum,RatInterval}
  (zero `ite` inside Props, zero calls to Tier-2 solver functions in hypotheses, zero orphaned specs).
-/
import Vendor.ConstellationCoreSingle

namespace HardConformalCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-- P1 (HC01): Hard pathwise coverage budget invariant `S_k = alpha * k + B - M_k >= 0`
    and `M_k <= alpha * k + B` (arXiv:2611.22646). -/
def HardBudgetInvariantSpec (alpha B M_k S_k : RatQ) (k : Nat) : Prop :=
  RatQ.le RatQ.zero S_k ∧
  RatQ.eqv S_k (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) B) M_k) ∧
  RatQ.le M_k (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) B)

/-- P1 (HC02): Budget exhaustion forces full-set clamping; unclamped miscoverage (`e_k = 1`)
    strictly breaches `S_k >= 0` whenever `S_{k-1} + alpha < 1`. -/
def FullSetClampNecessitySpec (S_prev alpha S_next : RatQ) : Prop :=
  RatQ.lt (RatQ.add S_prev alpha) RatQ.one →
  RatQ.eqv S_next (RatQ.sub (RatQ.add S_prev alpha) RatQ.one) →
  RatQ.lt S_next RatQ.zero

/-- P2 (HC03-HC04): Regularity size-coverage `FinSum` cumulative excess bracketing
    `c1 * sum delta <= sum excess <= c2 * sum delta`. -/
def SizeCoverageEnvelopeSpec {n : Nat} (c1 c2 : RatQ) (delta excess : Fin n → RatQ) : Prop :=
  RatQ.le (RatQ.mul c1 (sumFinRatQ delta)) (sumFinRatQ excess) ∧
  RatQ.le (sumFinRatQ excess) (RatQ.mul c2 (sumFinRatQ delta))

/-- P3 (HC05): Exact algebraic 3-regime minimax trichotomy separation
    `0 < 6(r - 1) < r^2 = T^{1/3} < r^3 = T^{1/2}` for `T = r^6`. -/
def TrichotomySeparationSpec (r : RatQ) : Prop :=
  RatQ.lt RatQ.zero (RatQ.mul (RatQ.ofInt 6) (RatQ.sub r RatQ.one)) ∧
  RatQ.lt (RatQ.mul (RatQ.ofInt 6) (RatQ.sub r RatQ.one)) (RatQ.mul r r) ∧
  RatQ.lt (RatQ.mul r r) (RatQ.mul (RatQ.mul r r) r)

/-- P3 (HC07): Exact rational 3-term AM-GM uniform-regime lower bound
    `cost^3 >= (27/4) * v1^2 * C * T` (`Omega(T^{1/3})`). -/
def UniformAmGmLowerBoundSpec (T v1 C cost : RatQ) : Prop :=
  RatQ.le
    (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.mkQ 27 4) (RatQ.sq v1)) C) T)
    (RatQ.mul (RatQ.mul cost cost) cost)

/-- P3 (HC08): Exact rational 2-term AM-GM hindsight-regime lower bound
    `cost^2 >= 4 * v1 * K * T` (`Omega(sqrt(T))`). -/
def HindsightAmGmLowerBoundSpec (T v1 K cost : RatQ) : Prop :=
  RatQ.le
    (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.ofInt 4) v1) K) T)
    (RatQ.sq cost)

/-- P4 (HC09): Distribution-free adaptive empirical-quantile domination
    `qHat + (dNom + eps) >= qStar + dNom` with bounded excess `<= c2 * (1 + 2*kappa) * dNom`. -/
def EmpiricalDominationSpec (qStar qHat eps dNom c2 kappa : RatQ) : Prop :=
  RatQ.le (RatQ.add qStar dNom) (RatQ.add qHat (RatQ.add dNom eps)) ∧
  RatQ.le
    (RatQ.mul c2 (RatQ.sub (RatQ.add qHat (RatQ.add dNom eps)) qStar))
    (RatQ.mul (RatQ.mul c2 (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt 2) kappa))) dNom)

/-- P5 (HC10): Channel-1 Connectome Evergreen CBF decay (`h_k >= (1 - gamma) * h_{k-1} >= 0`)
    and Ville excursion barrier envelope (`W_k = M_k - alpha * k <= B`). -/
def Channel1EvergreenVilleSpec (hPrev hNext gamma alpha B M_k W_k : RatQ) (k : Nat) : Prop :=
  RatQ.le RatQ.zero hNext ∧
  RatQ.le (RatQ.mul (RatQ.sub RatQ.one gamma) hPrev) hNext ∧
  RatQ.eqv W_k (RatQ.sub M_k (RatQ.mul alpha (RatQ.ofNat k))) ∧
  RatQ.le W_k B

end HardConformalCert.Spec
