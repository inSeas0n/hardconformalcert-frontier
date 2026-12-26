/-
  Negative Control 02 (P1 / HC02): Exhausted slack (`S_prev + alpha < 1`) with miscoverage `e_k = 1`
  falsely claimed to leave nonnegative next slack `S_k >= 0`. MUST fail with rc = 1.
-/
import HardConformalCert

open ConstellationCore
open HardConformalCert.Spec

theorem neg_02_exhausted_miss_claimed_nonneg :
    RatQ.le RatQ.zero (nextSlack (RatQ.mkQ 1 4) (RatQ.mkQ 1 10) RatQ.one) := by
  decide
