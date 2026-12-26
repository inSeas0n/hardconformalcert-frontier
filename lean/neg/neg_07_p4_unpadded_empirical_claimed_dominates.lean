/-
  Negative Control 07 (P4 / HC09): Unpadded empirical threshold `qHat + dNom` when `qHat = qStar - eps`
  falsely claimed to dominate the oracle threshold `qStar + dNom`. MUST fail with rc = 1.
-/
import HardConformalCert

open ConstellationCore
open HardConformalCert.Spec

theorem neg_07_unpadded_empirical_claimed_dominates :
    RatQ.le
      (RatQ.add (RatQ.ofInt 1) (RatQ.mkQ 1 5))
      (empiricalThreshold (RatQ.mkQ 9 10) (RatQ.mkQ 1 5) RatQ.zero) := by
  decide
