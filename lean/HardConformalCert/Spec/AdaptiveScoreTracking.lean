/-
  HardConformalCert.Spec.AdaptiveScoreTracking — Pillar P4 Tier-2 Empirical Quantile Tracking Models
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HardConformalCert.Core
import HardConformalCert.Spec.SecuritySpec

namespace HardConformalCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval
open HardConformalCert.Core

/-- Distribution-free adaptive empirical quantile step parameters (`HC09`). -/
structure EmpiricalStepParams where
  qStar : RatQ
  qHat : RatQ
  eps : RatQ
  dNom : RatQ
  c2 : RatQ
  kappa : RatQ
  c2_pos : RatQ.lt RatQ.zero c2
  eps_nonneg : RatQ.le RatQ.zero eps
  dNom_pos : RatQ.lt RatQ.zero dNom
  kappa_nonneg : RatQ.le RatQ.zero kappa
  qHat_lo : RatQ.le (RatQ.sub qStar eps) qHat
  qHat_hi : RatQ.le qHat (RatQ.add qStar eps)
  eps_bound : RatQ.le eps (RatQ.mul kappa dNom)

/-- Padded effective quantile inflation `d_eff = d_nom + eps`. -/
def effectiveInflation (dNom eps : RatQ) : RatQ :=
  RatQ.add dNom eps

/-- Adaptive empirical prediction threshold `q_hat + (d_nom + eps)`. -/
def empiricalThreshold (qHat dNom eps : RatQ) : RatQ :=
  RatQ.add qHat (effectiveInflation dNom eps)

/-- Constructive `ConstellationCore.RatInterval.QInterval` empirical confidence interval
    `[q_hat - eps, q_hat + eps]` built via `RatInterval.widenPad` + `RatInterval.singleton`. -/
def empiricalQuantileInterval (qHat eps : RatQ) (heps : RatQ.le RatQ.zero eps) : QInterval :=
  RatInterval.widenPad (RatInterval.singleton qHat) eps heps

/-- Adaptive excess factor `1 + 2 * kappa`. -/
def adaptiveOverheadFactor (kappa : RatQ) : RatQ :=
  RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt 2) kappa)

end HardConformalCert.Spec
