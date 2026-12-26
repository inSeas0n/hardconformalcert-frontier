/-
  Negative Control 04 (P3 / HC05 / W2): Reversed trichotomy order `r^2 <= 6(r - 1)`
  claimed at `r = 8` (`64 <= 42`). MUST fail with rc = 1.
-/
import HardConformalCert

open ConstellationCore
open HardConformalCert.Spec

theorem neg_04_trichotomy_r8_reversed :
    RatQ.le (uniformScale w2R) (logProxy w2R) := by
  decide
