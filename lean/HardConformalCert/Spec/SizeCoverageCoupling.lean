/-
  HardConformalCert.Spec.SizeCoverageCoupling — Pillar P2 Tier-2 Regularity Envelope Models
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HardConformalCert.Core
import HardConformalCert.Spec.SecuritySpec

namespace HardConformalCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.FinSum
open ConstellationCore.RatInterval
open HardConformalCert.Core

/-- Regularity constants `0 < c1 <= c2` coupling quantile inflation `delta_t >= 0`
    to expected excess prediction-set size `Delta_t in [c1 * delta_t, c2 * delta_t]`. -/
structure RegularityEnvelope where
  c1 : RatQ
  c2 : RatQ
  c1_pos : RatQ.lt RatQ.zero c1
  c1_le_c2 : RatQ.le c1 c2

/-- Pointwise size-coverage regularity coupling `c1 * delta <= excess <= c2 * delta`. -/
def PointwiseRegularity (reg : RegularityEnvelope) (delta excess : RatQ) : Prop :=
  RatQ.le (RatQ.mul reg.c1 delta) excess ∧
  RatQ.le excess (RatQ.mul reg.c2 delta)

/-- Constructive `ConstellationCore.RatInterval.QInterval` for single-round excess size
    `[c1 * delta, c2 * delta]` whenever `delta >= 0`. -/
def excessSizeInterval (reg : RegularityEnvelope) (delta : RatQ) (hd : RatQ.le RatQ.zero delta) :
    QInterval :=
  ⟨RatQ.mul reg.c1 delta,
   RatQ.mul reg.c2 delta,
   RatQ.mul_le_mul_of_nonneg_right reg.c1_le_c2 hd⟩

/-- Cumulative quantile inflation over `n` rounds via `ConstellationCore.LinAlg.sumFinRatQ`. -/
def cumInflation {n : Nat} (delta : Fin n → RatQ) : RatQ :=
  sumFinRatQ delta

/-- Cumulative excess prediction-set size over `n` rounds via `ConstellationCore.LinAlg.sumFinRatQ`. -/
def cumExcessSize {n : Nat} (excess : Fin n → RatQ) : RatQ :=
  sumFinRatQ excess

/-- Exact list-based cumulative excess computation for executable golden vectors. -/
def listSumRatQ : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (listSumRatQ xs)

/-- Exact integer-scaled `FinSum` cumulative excess helper. -/
def cumScaledInt (n : Nat) (c : Int) (deltaInt : Fin n → Int) : Int :=
  FinSum.finSum n (fun i => c * deltaInt i)

end HardConformalCert.Spec
