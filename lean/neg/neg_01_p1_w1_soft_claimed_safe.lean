/-
  Negative Control 01 (P1 / W1): Unclamped soft conformal step (`S_soft = -9/10`)
  falsely claimed to satisfy `HardBudgetInvariantSpec`. MUST fail with rc = 1.
-/
import HardConformalCert

open HardConformalCert.Spec

theorem neg_01_w1_soft_claimed_safe :
    HardBudgetInvariantSpec w1Alpha w1Budget w1MSoft w1SSoft 4 := by
  unfold HardBudgetInvariantSpec
  decide
