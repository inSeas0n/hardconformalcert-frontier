/-
  Negative Control 08 (P5 / HC10): Ville barrier breach (`W_k = M_k - alpha*k = 7/10 > B = 1/2`,
  `h_k = -1/5 < 0`) falsely claimed to satisfy `Channel1EvergreenVilleSpec`. MUST fail with rc = 1.
-/
import HardConformalCert

open ConstellationCore
open HardConformalCert.Spec

theorem neg_08_channel1_ville_breach_claimed_safe :
    Channel1EvergreenVilleSpec
      (RatQ.mkQ 1 2)
      (RatQ.mkQ (-1) 5)
      (RatQ.mkQ 1 5)
      (RatQ.mkQ 1 10)
      (RatQ.mkQ 1 2)
      (RatQ.mkQ 11 10)
      (villeExcursion (RatQ.mkQ 11 10) (RatQ.mkQ 1 10) 4)
      4 := by
  unfold Channel1EvergreenVilleSpec
  decide
