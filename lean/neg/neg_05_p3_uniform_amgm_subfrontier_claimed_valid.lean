/-
  Negative Control 05 (P3 / HC07 / W3): Sub-frontier cost `11 < 12` falsely claimed to satisfy
  the 3-term AM-GM `UniformAmGmLowerBoundSpec` at `T=8, v1=1, C=32`. MUST fail with rc = 1.
-/
import HardConformalCert

open ConstellationCore
open HardConformalCert.Spec

theorem neg_05_uniform_amgm_subfrontier_claimed_valid :
    UniformAmGmLowerBoundSpec w3Tu w3V1 w3Cu (RatQ.ofInt 11) := by
  unfold UniformAmGmLowerBoundSpec
  decide
