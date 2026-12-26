/-
  Negative Control 06 (P3 / HC08 / W3): Sub-frontier cost `7 < 8` falsely claimed to satisfy
  the 2-term AM-GM `HindsightAmGmLowerBoundSpec` at `T=4, v1=1, K=4`. MUST fail with rc = 1.
-/
import HardConformalCert

open ConstellationCore
open HardConformalCert.Spec

theorem neg_06_hindsight_amgm_subfrontier_claimed_valid :
    HindsightAmGmLowerBoundSpec w3Th w3V1 w3Kh (RatQ.ofInt 7) := by
  unfold HindsightAmGmLowerBoundSpec
  decide
