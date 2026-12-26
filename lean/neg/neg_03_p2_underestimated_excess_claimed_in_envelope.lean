/-
  Negative Control 03 (P2 / HC04): Cumulative excess below `c1 * sum delta`
  falsely claimed to satisfy `SizeCoverageEnvelopeSpec`. MUST fail with rc = 1.
-/
import HardConformalCert

open ConstellationCore
open HardConformalCert.Spec

private def negDelta2 : Fin 2 → RatQ
  | ⟨0, _⟩ => RatQ.mkQ 1 2
  | ⟨1, _⟩ => RatQ.mkQ 1 2

private def negExcessUnder2 : Fin 2 → RatQ
  | ⟨0, _⟩ => RatQ.mkQ 1 4
  | ⟨1, _⟩ => RatQ.mkQ 1 4

theorem neg_03_underestimated_excess_claimed_in_envelope :
    SizeCoverageEnvelopeSpec (RatQ.ofInt 1) (RatQ.ofInt 2) negDelta2 negExcessUnder2 := by
  unfold SizeCoverageEnvelopeSpec
  decide
