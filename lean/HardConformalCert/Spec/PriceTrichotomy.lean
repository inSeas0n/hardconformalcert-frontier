/-
  HardConformalCert.Spec.PriceTrichotomy — Pillar P3 Tier-2 3-Regime Minimax Trichotomy Models
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HardConformalCert.Core
import HardConformalCert.Spec.SecuritySpec

namespace HardConformalCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open HardConformalCert.Core

/-- Three minimax excess-cost regimes of hard online conformal prediction (`arXiv:2611.22646`). -/
inductive ConformalRegime where
  | fixedHorizon
  | uniformOverK
  | hindsightWorstCase
  deriving Repr, DecidableEq

/-- Exact rational upper proxy for `ln(r^6) = 6 ln(r) <= 6(r - 1)`. -/
def logProxy (r : RatQ) : RatQ :=
  RatQ.mul (RatQ.ofInt 6) (RatQ.sub r RatQ.one)

/-- Exact `T^{1/3} = r^2` scale at `T = r^6`. -/
def uniformScale (r : RatQ) : RatQ :=
  RatQ.mul r r

/-- Exact `T^{1/2} = r^3` scale at `T = r^6`. -/
def hindsightScale (r : RatQ) : RatQ :=
  hcCube r

/-- Uniform-regime tradeoff objective `T * v1 * delta + C / (T * delta^2)` (`HC07`). -/
def uniformTradeoffCost (T v1 C delta : RatQ)
    (hT : RatQ.lt RatQ.zero T) (hd : RatQ.lt RatQ.zero delta) : RatQ :=
  let denPos : RatQ.lt RatQ.zero (RatQ.mul T (RatQ.sq delta)) :=
    RatQ.mul_pos hT (RatQ.mul_pos hd hd)
  RatQ.add (RatQ.mul (RatQ.mul T v1) delta) (RatQ.divPos C (RatQ.mul T (RatQ.sq delta)) denPos)

/-- Hindsight-regime tradeoff objective `T * v1 * delta + K / delta` (`HC08`). -/
def hindsightTradeoffCost (T v1 K delta : RatQ) (hd : RatQ.lt RatQ.zero delta) : RatQ :=
  RatQ.add (RatQ.mul (RatQ.mul T v1) delta) (RatQ.divPos K delta hd)

/-- Concrete `W2` trichotomy witness at `r = 8` (`T = 8^6 = 262,144`): `42 < 64 < 512`. -/
def w2R : RatQ := RatQ.ofInt 8
def w2LogUpper : RatQ := logProxy w2R
def w2TThird : RatQ := uniformScale w2R
def w2THalf : RatQ := hindsightScale w2R
def w2HorizonT : RatQ := hcPow6 w2R

/-- Concrete `W3` exact AM-GM tightness witnesses for both `Omega(T^{1/3})` and `Omega(sqrt(T))`. -/
def w3Tu : RatQ := RatQ.ofInt 8
def w3V1 : RatQ := RatQ.one
def w3Cu : RatQ := RatQ.ofInt 32
def w3Du : RatQ := RatQ.one
def w3CostUnif : RatQ := uniformTradeoffCost w3Tu w3V1 w3Cu w3Du (by decide) (by decide)

def w3Th : RatQ := RatQ.ofInt 4
def w3Kh : RatQ := RatQ.ofInt 4
def w3Dh : RatQ := RatQ.one
def w3CostHind : RatQ := hindsightTradeoffCost w3Th w3V1 w3Kh w3Dh (by decide)

end HardConformalCert.Spec
