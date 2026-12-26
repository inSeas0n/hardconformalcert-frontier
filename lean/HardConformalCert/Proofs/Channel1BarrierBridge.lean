/-
  HardConformalCert.Proofs.Channel1BarrierBridge — Pillar P5 Proofs (HC10, Evergreen CBF & Ville Bridge)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import HardConformalCert.Spec.Channel1BarrierBridge

namespace HardConformalCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open HardConformalCert.Core
open HardConformalCert.Spec

/-- P5 Exact Slack–Ville Isomorphism: `S_k = alpha * k + B - M_k` and `W_k = M_k - alpha * k`
    satisfy `S_k ≈ B - W_k`, so `S_k >= 0 ↔ W_k <= B`. -/
theorem p5_slack_ville_isomorphism (alpha B M_k S_k W_k : RatQ) (k : Nat)
    (hS : RatQ.eqv S_k (RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) B) M_k))
    (hW : RatQ.eqv W_k (villeExcursion M_k alpha k)) :
    RatQ.eqv S_k (RatQ.sub B W_k) ∧ (RatQ.le RatQ.zero S_k ↔ RatQ.le W_k B) := by
  let ak := RatQ.mul alpha (RatQ.ofNat k)
  have hnegW : RatQ.eqv (RatQ.neg (RatQ.sub M_k ak)) (RatQ.sub ak M_k) := by
    show (-(M_k.num * (ak.den : Int) + (-ak.num) * (M_k.den : Int))) * ((ak.den * M_k.den : Nat) : Int) =
         (ak.num * (M_k.den : Int) + (-M_k.num) * (ak.den : Int)) * ((M_k.den * ak.den : Nat) : Int)
    rw [Int.neg_add, Int.neg_mul, Int.neg_neg, Int.neg_mul, Int.add_comm, Nat.mul_comm ak.den M_k.den]
  have hSW : RatQ.eqv S_k (RatQ.sub B W_k) := by
    have h1 : RatQ.eqv (RatQ.sub (RatQ.add ak B) M_k) (RatQ.add B (RatQ.sub ak M_k)) :=
      RatQ.eqv_trans
        (hcSub_eqv_congr (RatQ.add_comm_eqv ak B) (RatQ.eqv_refl M_k))
        (RatQ.add_assoc_eqv B ak (RatQ.neg M_k))
    have h2 : RatQ.eqv (RatQ.add B (RatQ.sub ak M_k)) (RatQ.sub B (RatQ.sub M_k ak)) :=
      RatQ.add_eqv_congr (RatQ.eqv_refl B) (RatQ.eqv_symm hnegW)
    have h3 : RatQ.eqv (RatQ.sub B (RatQ.sub M_k ak)) (RatQ.sub B W_k) :=
      hcSub_eqv_congr (RatQ.eqv_refl B) (RatQ.eqv_symm hW)
    exact RatQ.eqv_trans hS (RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3))
  have hiff : RatQ.le RatQ.zero S_k ↔ RatQ.le W_k B := by
    constructor
    · intro hnn
      exact (hcSub_nonneg_iff_le W_k B).mp (RatQ.le_of_eqv_right hSW hnn)
    · intro hle
      exact RatQ.le_of_eqv_right (RatQ.eqv_symm hSW) ((hcSub_nonneg_iff_le W_k B).mpr hle)
  exact ⟨hSW, hiff⟩

/-- P5 (`HC10`): Channel-1 Connectome Evergreen CBF & Ville barrier bridge
    (`Channel1EvergreenVilleSpec`), directly invoking `ConstellationCore.RatQ.cbf_discrete_margin_preserve`. -/
theorem hc10_channel1_cbf_ville_bridge (S : Channel1BridgeState) :
    Channel1EvergreenVilleSpec S.h_prev S.h_k S.gamma S.alpha S.B S.M_k S.W_k S.k := by
  have hret_nn : RatQ.le RatQ.zero (cbfRetention S.gamma) :=
    (hcSub_nonneg_iff_le S.gamma RatQ.one).mpr S.gamma_le_one
  have h_k_nn : RatQ.le RatQ.zero S.h_k :=
    RatQ.cbf_discrete_margin_preserve hret_nn S.h_prev_nonneg S.cbf_decay
  have hS_nn : RatQ.le RatQ.zero S.S_k :=
    RatQ.le_of_eqv_right S.h_k_eq_S_k h_k_nn
  have hiso := p5_slack_ville_isomorphism S.alpha S.B S.M_k S.S_k S.W_k S.k S.S_k_def S.W_k_def
  have hWle : RatQ.le S.W_k S.B := hiso.2.mp hS_nn
  exact ⟨h_k_nn, S.cbf_decay, S.W_k_def, hWle⟩

/-- P5 Evergreen Surface-Cap Forward Invariance:
    `evergreenHeadroom sCap sEff >= 0 ↔ sEff <= sCap`, and 1-step CBF decay preserves `sEff_next <= sCap`. -/
theorem p5_evergreen_surface_cap_safety
    (sCap sEffPrev sEffNext gamma : RatQ)
    (hgamma : RatQ.le gamma RatQ.one)
    (hprev : RatQ.le sEffPrev sCap)
    (hdecay : RatQ.le (RatQ.mul (cbfRetention gamma) (evergreenHeadroom sCap sEffPrev))
                      (evergreenHeadroom sCap sEffNext)) :
    RatQ.le RatQ.zero (evergreenHeadroom sCap sEffNext) ∧ RatQ.le sEffNext sCap := by
  have hret_nn : RatQ.le RatQ.zero (cbfRetention gamma) :=
    (hcSub_nonneg_iff_le gamma RatQ.one).mpr hgamma
  have hprev_nn : RatQ.le RatQ.zero (evergreenHeadroom sCap sEffPrev) :=
    (hcSub_nonneg_iff_le sEffPrev sCap).mpr hprev
  have hnext_nn : RatQ.le RatQ.zero (evergreenHeadroom sCap sEffNext) :=
    RatQ.cbf_discrete_margin_preserve hret_nn hprev_nn hdecay
  exact ⟨hnext_nn, (hcSub_nonneg_iff_le sEffNext sCap).mp hnext_nn⟩

/-- P5 Multi-Step Discrete CBF Forward Invariance:
    Any `Nat`-indexed barrier trajectory satisfying `h (t+1) >= (1 - gamma) * h t` with `h 0 >= 0`
    and `gamma <= 1` stays nonnegative at every horizon `steps`. -/
theorem p5_k_step_cbf_forward_invariance
    (gamma : RatQ) (h : Nat → RatQ) (hgamma : RatQ.le gamma RatQ.one)
    (h0 : RatQ.le RatQ.zero (h 0))
    (hstep : ∀ t : Nat, RatQ.le (RatQ.mul (cbfRetention gamma) (h t)) (h (t + 1))) :
    ∀ steps : Nat, RatQ.le RatQ.zero (h steps) := by
  have hret_nn : RatQ.le RatQ.zero (cbfRetention gamma) :=
    (hcSub_nonneg_iff_le gamma RatQ.one).mpr hgamma
  intro steps
  induction steps with
  | zero => exact h0
  | succ t ih => exact RatQ.cbf_discrete_margin_preserve hret_nn ih (hstep t)

/-- P5 Concrete Connectome Cap Witness: `S* = 200/3 > 0`, and `active_surface_count <= 28`
    has strictly positive headroom `h >= 116/3 > 0`. -/
theorem p5_connectome_surface_cap_witness :
    RatQ.lt RatQ.zero connectomeSurfaceCap ∧
    RatQ.eqv (evergreenHeadroom connectomeSurfaceCap (RatQ.ofNat 28)) (RatQ.mkQ 116 3) ∧
    RatQ.lt RatQ.zero (evergreenHeadroom connectomeSurfaceCap (RatQ.ofNat 28)) :=
  ⟨by decide, by decide, by decide⟩

end HardConformalCert.Proofs
