/-
  HardConformalCert.Proofs.SizeCoverageCoupling — Pillar P2 Proofs (HC03, HC04, FinSum Bracketing)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import HardConformalCert.Spec.SizeCoverageCoupling

namespace HardConformalCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.FinSum
open ConstellationCore.RatInterval
open HardConformalCert.Core
open HardConformalCert.Spec

/-- P2 (`HC03`): Monotone regularity size-coverage coupling:
    `ex1 >= 0`, `d1 = 0 -> ex1 = 0`, `c1 * d1 < c1 * d2`, and `ex2 > 0` for `0 <= d1 < d2`. -/
theorem hc03_monotone_regularity_coupling
    (reg : RegularityEnvelope) (d1 d2 ex1 ex2 : RatQ)
    (hd1 : RatQ.le RatQ.zero d1) (hd12 : RatQ.lt d1 d2)
    (h1 : PointwiseRegularity reg d1 ex1) (h2 : PointwiseRegularity reg d2 ex2) :
    RatQ.le RatQ.zero ex1 ∧
    (RatQ.eqv d1 RatQ.zero → RatQ.eqv ex1 RatQ.zero) ∧
    RatQ.lt (RatQ.mul reg.c1 d1) (RatQ.mul reg.c1 d2) ∧
    RatQ.lt RatQ.zero ex2 := by
  have hc1_nn : RatQ.le RatQ.zero reg.c1 := RatQ.le_of_lt reg.c1_pos
  have hex1_nn : RatQ.le RatQ.zero ex1 :=
    RatQ.le_trans (RatQ.mul_nonneg hc1_nn hd1) h1.1
  have hzero : RatQ.eqv d1 RatQ.zero → RatQ.eqv ex1 RatQ.zero := by
    intro hd0
    have hlo0 : RatQ.eqv (RatQ.mul reg.c1 d1) RatQ.zero :=
      RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl reg.c1) hd0) (hcMul_zero_eqv reg.c1)
    have hhi0 : RatQ.eqv (RatQ.mul reg.c2 d1) RatQ.zero :=
      RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl reg.c2) hd0) (hcMul_zero_eqv reg.c2)
    exact RatQ.le_antisymm_eqv
      (RatQ.le_of_eqv_right hhi0 h1.2)
      (RatQ.le_of_eqv_left hlo0 h1.1)
  have hstrict : RatQ.lt (RatQ.mul reg.c1 d1) (RatQ.mul reg.c1 d2) :=
    hcMul_lt_mul_of_pos_left hd12 reg.c1_pos
  have hd2_pos : RatQ.lt RatQ.zero d2 := RatQ.lt_of_le_of_lt hd1 hd12
  have hex2_pos : RatQ.lt RatQ.zero ex2 :=
    RatQ.lt_of_lt_of_le (RatQ.mul_pos reg.c1_pos hd2_pos) h2.1
  exact ⟨hex1_nn, hzero, hstrict, hex2_pos⟩

/-- P2 (`RatInterval` Coupling): Pointwise regularity is equivalent to `ConstellationCore.RatInterval`
    containment `ex in [c1 * d, c2 * d]` with nonnegative interval width `(c2 - c1) * d >= 0`. -/
theorem hc03_excess_in_qinterval
    (reg : RegularityEnvelope) (d ex : RatQ) (hd : RatQ.le RatQ.zero d) :
    (PointwiseRegularity reg d ex ↔ RatInterval.contains (excessSizeInterval reg d hd) ex) ∧
    RatQ.le RatQ.zero (RatInterval.width (excessSizeInterval reg d hd)) :=
  ⟨Iff.rfl, RatInterval.width_nonneg (excessSizeInterval reg d hd)⟩

/-- P2 (`HC04` 2-Step Core): Rational 2-step excess-size telescoping bracket. -/
theorem hc04_two_step_bracketing
    (reg : RegularityEnvelope) (d1 d2 ex1 ex2 : RatQ)
    (h1 : PointwiseRegularity reg d1 ex1) (h2 : PointwiseRegularity reg d2 ex2) :
    RatQ.le (RatQ.mul reg.c1 (RatQ.add d1 d2)) (RatQ.add ex1 ex2) ∧
    RatQ.le (RatQ.add ex1 ex2) (RatQ.mul reg.c2 (RatQ.add d1 d2)) := by
  have hlo := RatQ.add_le_add h1.1 h2.1
  have hhi := RatQ.add_le_add h1.2 h2.2
  exact ⟨RatQ.le_of_eqv_left (RatQ.eqv_symm (RatQ.mul_add_eqv reg.c1 d1 d2)) hlo,
         RatQ.le_of_eqv_right (RatQ.eqv_symm (RatQ.mul_add_eqv reg.c2 d1 d2)) hhi⟩

/-- P2 (`HC04` Arbitrary-Horizon `FinSum` Bracketing): For any horizon `n : Nat`,
    pointwise regularity lifts directly to `SizeCoverageEnvelopeSpec`:
    `c1 * sumFinRatQ delta <= sumFinRatQ excess <= c2 * sumFinRatQ delta`. -/
theorem hc04_finsum_cumulative_bracketing
    {n : Nat} (reg : RegularityEnvelope) (delta excess : Fin n → RatQ)
    (hpw : ∀ i : Fin n, PointwiseRegularity reg (delta i) (excess i)) :
    SizeCoverageEnvelopeSpec reg.c1 reg.c2 delta excess := by
  have hlo1 : RatQ.le (sumFinRatQ (fun i => RatQ.mul reg.c1 (delta i))) (sumFinRatQ excess) :=
    hcSumFinRatQ_le_of_pointwise (fun i => (hpw i).1)
  have hhi1 : RatQ.le (sumFinRatQ excess) (sumFinRatQ (fun i => RatQ.mul reg.c2 (delta i))) :=
    hcSumFinRatQ_le_of_pointwise (fun i => (hpw i).2)
  exact ⟨RatQ.le_of_eqv_left (hcSumFinRatQ_scale_left reg.c1 delta) hlo1,
         RatQ.le_of_eqv_right (hcSumFinRatQ_scale_left reg.c2 delta) hhi1⟩

/-- P2 (`FinSum` Integer-Scaled Coupling): Direct `ConstellationCore.FinSum` bracketing over
    exact common-denominator integer numerators. -/
theorem p2_finsum_int_scaled_bracketing
    (n : Nat) (c1 c2 : Int) (deltaInt excessInt : Fin n → Int)
    (hpw : ∀ i : Fin n, c1 * deltaInt i ≤ excessInt i ∧ excessInt i ≤ c2 * deltaInt i) :
    c1 * FinSum.finSum n deltaInt ≤ FinSum.finSum n excessInt ∧
    FinSum.finSum n excessInt ≤ c2 * FinSum.finSum n deltaInt := by
  have hlo := FinSum.finSum_le_of_pointwise (fun i => (hpw i).1)
  have hhi := FinSum.finSum_le_of_pointwise (fun i => (hpw i).2)
  rw [FinSum.finSum_scale c1 deltaInt] at hlo
  rw [FinSum.finSum_scale c2 deltaInt] at hhi
  exact ⟨hlo, hhi⟩

/-- P2 Constant-Inflation Horizon Bound: Constant quantile inflation `d` over `T` rounds yields
    `c1 * (d * T) <= sumFinRatQ excess <= c2 * (d * T)`. -/
theorem p2_constant_inflation_cumulative_bounds
    (T : Nat) (reg : RegularityEnvelope) (d : RatQ) (excess : Fin T → RatQ)
    (hpw : ∀ i : Fin T, PointwiseRegularity reg d (excess i)) :
    RatQ.le (RatQ.mul reg.c1 (RatQ.mul d (RatQ.ofNat T))) (sumFinRatQ excess) ∧
    RatQ.le (sumFinRatQ excess) (RatQ.mul reg.c2 (RatQ.mul d (RatQ.ofNat T))) := by
  have hbr := hc04_finsum_cumulative_bracketing reg (fun _ => d) excess hpw
  have hconst := hcSumFinRatQ_const T d
  exact ⟨RatQ.le_of_eqv_left (RatQ.mul_eqv_congr (RatQ.eqv_refl reg.c1) hconst) hbr.1,
         RatQ.le_of_eqv_right (RatQ.mul_eqv_congr (RatQ.eqv_refl reg.c2) hconst) hbr.2⟩

/-- P2 Minkowski Interval Sum: 2-step cumulative excess lies inside the Minkowski interval sum
    `RatInterval.add (excessSizeInterval reg d1 hd1) (excessSizeInterval reg d2 hd2)`. -/
theorem p2_excess_interval_minkowski_sum
    (reg : RegularityEnvelope) (d1 d2 ex1 ex2 : RatQ)
    (hd1 : RatQ.le RatQ.zero d1) (hd2 : RatQ.le RatQ.zero d2)
    (h1 : PointwiseRegularity reg d1 ex1) (h2 : PointwiseRegularity reg d2 ex2) :
    RatInterval.contains
      (RatInterval.add (excessSizeInterval reg d1 hd1) (excessSizeInterval reg d2 hd2))
      (RatQ.add ex1 ex2) :=
  RatInterval.add_contains h1 h2

end HardConformalCert.Proofs
