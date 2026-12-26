/-
  HardConformalCert.Spec.Channel1BarrierBridge — Pillar P5 Tier-2 Channel-1 Connectome Evergreen CBF & Ville Bridge
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HardConformalCert.Core
import HardConformalCert.Spec.SecuritySpec

namespace HardConformalCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open HardConformalCert.Core

/-- Channel-1 Connectome bridge state uniting hard conformal slack `S_k`,
    Evergreen CBF barrier value `h_k`, decay rate `gamma in (0, 1]`,
    and Ville excursion martingale envelope `W_k = M_k - alpha * k`. -/
structure Channel1BridgeState where
  alpha : RatQ
  B : RatQ
  k : Nat
  M_k : RatQ
  S_k : RatQ
  h_prev : RatQ
  h_k : RatQ
  gamma : RatQ
  W_k : RatQ
  alpha_pos : RatQ.lt RatQ.zero alpha
  alpha_lt_one : RatQ.lt alpha RatQ.one
  B_nonneg : RatQ.le RatQ.zero B
  gamma_pos : RatQ.lt RatQ.zero gamma
  gamma_le_one : RatQ.le gamma RatQ.one
  h_prev_nonneg : RatQ.le RatQ.zero h_prev
  S_k_def : RatQ.eqv S_k (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) B) M_k)
  h_k_eq_S_k : RatQ.eqv h_k S_k
  cbf_decay : RatQ.le (RatQ.mul (RatQ.sub RatQ.one gamma) h_prev) h_k
  W_k_def : RatQ.eqv W_k (RatQ.sub M_k (RatQ.mul alpha (RatQ.ofNat k)))

/-- Ville excursion martingale process `W_k = M_k - alpha * k`. -/
def villeExcursion (M_k alpha : RatQ) (k : Nat) : RatQ :=
  RatQ.sub M_k (RatQ.mul alpha (RatQ.ofNat k))

/-- Evergreen discrete CBF retention factor `1 - gamma`. -/
def cbfRetention (gamma : RatQ) : RatQ :=
  RatQ.sub RatQ.one gamma

/-- Evergreen surface headroom `h = S* - S_eff`. -/
def evergreenHeadroom (sCap sEff : RatQ) : RatQ :=
  RatQ.sub sCap sEff

/-- Connectome Evergreen surface cap constant `S* = 200 / 3` (`66.67`). -/
def connectomeSurfaceCap : RatQ := RatQ.mkQ 200 3

end HardConformalCert.Spec
