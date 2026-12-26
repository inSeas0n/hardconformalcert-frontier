/-
  HardConformalCert.Proofs.AdaptiveScoreTracking — Pillar P4 Proofs (HC09, Empirical Domination)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import HardConformalCert.Spec.AdaptiveScoreTracking

namespace HardConformalCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.RatInterval
open HardConformalCert.Core
open HardConformalCert.Spec

/-- P4 (`HC09`): Distribution-free adaptive empirical-quantile domination and excess bound
    (`EmpiricalDominationSpec`): `|qHat - qStar| <= eps <= kappa * dNom` implies
    `qHat + (dNom + eps) >= qStar + dNom` and
    `c2 * ((qHat + (dNom + eps)) - qStar) <= c2 * (1 + 2*kappa) * dNom`. -/
theorem hc09_empirical_quantile_domination (P : EmpiricalStepParams) :
    EmpiricalDominationSpec P.qStar P.qHat P.eps P.dNom P.c2 P.kappa := by
  -- Part 1: qStar + dNom <= qHat + (dNom + eps)
  have h1_add : RatQ.le (RatQ.add (RatQ.sub P.qStar P.eps) (RatQ.add P.dNom P.eps))
                        (RatQ.add P.qHat (RatQ.add P.dNom P.eps)) :=
    hcAdd_le_add_right (RatQ.add P.dNom P.eps) P.qHat_lo
  have h1_cancel : RatQ.eqv
      (RatQ.add (RatQ.sub P.qStar P.eps) (RatQ.add P.dNom P.eps))
      (RatQ.add P.qStar P.dNom) := by
    have ha := RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.sub P.qStar P.eps))
      (RatQ.add_comm_eqv P.dNom P.eps)
    have hb := RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.sub P.qStar P.eps) P.eps P.dNom)
    have hc := RatQ.add_eqv_congr (hcSub_add_cancel_eqv P.qStar P.eps) (RatQ.eqv_refl P.dNom)
    exact RatQ.eqv_trans ha (RatQ.eqv_trans hb hc)
  have hdom : RatQ.le (RatQ.add P.qStar P.dNom) (RatQ.add P.qHat (RatQ.add P.dNom P.eps)) :=
    RatQ.le_of_eqv_left h1_cancel h1_add
  -- Part 2: (qHat + (dNom + eps)) - qStar <= (1 + 2*kappa) * dNom
  have h2_step1 : RatQ.le
      (RatQ.sub (RatQ.add P.qHat (RatQ.add P.dNom P.eps)) P.qStar)
      (RatQ.sub (RatQ.add (RatQ.add P.qStar P.eps) (RatQ.add P.dNom P.eps)) P.qStar) :=
    hcSub_le_sub (hcAdd_le_add_right (RatQ.add P.dNom P.eps) P.qHat_hi) (RatQ.le_refl P.qStar)
  have h2_simp : RatQ.eqv
      (RatQ.sub (RatQ.add (RatQ.add P.qStar P.eps) (RatQ.add P.dNom P.eps)) P.qStar)
      (RatQ.add P.dNom (RatQ.mul (RatQ.ofInt 2) P.eps)) := by
    have ht1 : RatQ.eqv
        (RatQ.add (RatQ.add P.qStar P.eps) (RatQ.add P.dNom P.eps))
        (RatQ.add (RatQ.add P.dNom (RatQ.add P.eps P.eps)) P.qStar) := by
      have s1 := RatQ.add_assoc_eqv P.qStar P.eps (RatQ.add P.dNom P.eps)
      have s2 : RatQ.eqv (RatQ.add P.eps (RatQ.add P.dNom P.eps))
                         (RatQ.add P.dNom (RatQ.add P.eps P.eps)) :=
        RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv P.eps P.dNom P.eps))
          (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.add_comm_eqv P.eps P.dNom) (RatQ.eqv_refl P.eps))
            (RatQ.add_assoc_eqv P.dNom P.eps P.eps))
      exact RatQ.eqv_trans s1
        (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl P.qStar) s2)
          (RatQ.add_comm_eqv P.qStar _))
    have ht2 := RatQ.eqv_trans
      (hcSub_eqv_congr ht1 (RatQ.eqv_refl P.qStar))
      (hcAdd_sub_cancel_eqv (RatQ.add P.dNom (RatQ.add P.eps P.eps)) P.qStar)
    have h2eps : RatQ.eqv (RatQ.add P.eps P.eps) (RatQ.mul (RatQ.ofInt 2) P.eps) :=
      RatQ.eqv_trans
        (RatQ.add_eqv_congr (RatQ.eqv_symm (RatQ.one_mul_eqv P.eps)) (RatQ.eqv_symm (RatQ.one_mul_eqv P.eps)))
        (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_mul_eqv RatQ.one RatQ.one P.eps))
          (RatQ.mul_eqv_congr (by decide : RatQ.eqv (RatQ.add RatQ.one RatQ.one) (RatQ.ofInt 2))
            (RatQ.eqv_refl P.eps)))
    exact RatQ.eqv_trans ht2 (RatQ.add_eqv_congr (RatQ.eqv_refl P.dNom) h2eps)
  have h2_bound : RatQ.le
      (RatQ.add P.dNom (RatQ.mul (RatQ.ofInt 2) P.eps))
      (RatQ.mul (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt 2) P.kappa)) P.dNom) := by
    have h2eps_le : RatQ.le (RatQ.mul (RatQ.ofInt 2) P.eps)
                            (RatQ.mul (RatQ.ofInt 2) (RatQ.mul P.kappa P.dNom)) :=
      RatQ.mul_le_mul_of_nonneg_left P.eps_bound (by decide : RatQ.le RatQ.zero (RatQ.ofInt 2))
    have hadd := hcAdd_le_add_left P.dNom h2eps_le
    have hfact : RatQ.eqv
        (RatQ.add P.dNom (RatQ.mul (RatQ.ofInt 2) (RatQ.mul P.kappa P.dNom)))
        (RatQ.mul (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt 2) P.kappa)) P.dNom) :=
      RatQ.eqv_trans
        (RatQ.add_eqv_congr
          (RatQ.eqv_symm (RatQ.one_mul_eqv P.dNom))
          (RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.ofInt 2) P.kappa P.dNom)))
        (RatQ.eqv_symm (RatQ.add_mul_eqv RatQ.one (RatQ.mul (RatQ.ofInt 2) P.kappa) P.dNom))
    exact RatQ.le_of_eqv_right hfact hadd
  have hinner : RatQ.le
      (RatQ.sub (RatQ.add P.qHat (RatQ.add P.dNom P.eps)) P.qStar)
      (RatQ.mul (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt 2) P.kappa)) P.dNom) :=
    RatQ.le_trans (RatQ.le_of_eqv_right h2_simp h2_step1) h2_bound
  have hscaled := RatQ.mul_le_mul_of_nonneg_left hinner (RatQ.le_of_lt P.c2_pos)
  have hassoc := RatQ.eqv_symm
    (RatQ.mul_assoc_eqv P.c2 (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt 2) P.kappa)) P.dNom)
  exact ⟨hdom, RatQ.le_of_eqv_right hassoc hscaled⟩

/-- P4 (`RatInterval` Containment): The true oracle quantile `qStar` lies inside the
    empirical confidence interval `empiricalQuantileInterval qHat eps = [qHat - eps, qHat + eps]`. -/
theorem p4_qstar_in_empirical_interval (P : EmpiricalStepParams) :
    RatInterval.contains (empiricalQuantileInterval P.qHat P.eps P.eps_nonneg) P.qStar := by
  unfold RatInterval.contains empiricalQuantileInterval RatInterval.widenPad RatInterval.singleton
  constructor
  · have h := hcSub_le_sub P.qHat_hi (RatQ.le_refl P.eps)
    exact RatQ.le_of_eqv_right (hcAdd_sub_cancel_eqv P.qStar P.eps) h
  · have h := hcAdd_le_add_right P.eps P.qHat_lo
    exact RatQ.le_of_eqv_left (hcSub_add_cancel_eqv P.qStar P.eps) h

/-- P4 Strictly Positive Effective Excess: `empiricalThreshold - qStar >= dNom > 0`. -/
theorem p4_empirical_excess_pos (P : EmpiricalStepParams) :
    RatQ.le P.dNom (RatQ.sub (empiricalThreshold P.qHat P.dNom P.eps) P.qStar) ∧
    RatQ.lt RatQ.zero (RatQ.sub (empiricalThreshold P.qHat P.dNom P.eps) P.qStar) := by
  have hdom := (hc09_empirical_quantile_domination P).1
  have hsub := hcSub_le_sub hdom (RatQ.le_refl P.qStar)
  have hsimp : RatQ.eqv (RatQ.sub (RatQ.add P.qStar P.dNom) P.qStar) P.dNom :=
    RatQ.eqv_trans (hcSub_eqv_congr (RatQ.add_comm_eqv P.qStar P.dNom) (RatQ.eqv_refl P.qStar))
      (hcAdd_sub_cancel_eqv P.dNom P.qStar)
  have hge : RatQ.le P.dNom (RatQ.sub (empiricalThreshold P.qHat P.dNom P.eps) P.qStar) :=
    RatQ.le_of_eqv_left hsimp hsub
  exact ⟨hge, RatQ.lt_of_lt_of_le P.dNom_pos hge⟩

/-- P4 Cumulative Adaptive Excess Bound over `Fin n`:
    Summing empirical steps with shared `(c2, kappa)` preserves the `(1 + 2*kappa)` factor globally. -/
theorem p4_cumulative_empirical_excess_bound
    {n : Nat} (c2 kappa : RatQ) (steps : Fin n → EmpiricalStepParams)
    (hc2 : ∀ i : Fin n, (steps i).c2 = c2)
    (hkap : ∀ i : Fin n, (steps i).kappa = kappa) :
    RatQ.le
      (sumFinRatQ (fun i =>
        RatQ.mul c2 (RatQ.sub (empiricalThreshold (steps i).qHat (steps i).dNom (steps i).eps)
                              (steps i).qStar)))
      (RatQ.mul (RatQ.mul c2 (adaptiveOverheadFactor kappa))
                (sumFinRatQ (fun i => (steps i).dNom))) := by
  have hpw : ∀ i : Fin n,
      RatQ.le
        (RatQ.mul c2 (RatQ.sub (empiricalThreshold (steps i).qHat (steps i).dNom (steps i).eps)
                               (steps i).qStar))
        (RatQ.mul (RatQ.mul c2 (adaptiveOverheadFactor kappa)) (steps i).dNom) := by
    intro i
    have hstep := (hc09_empirical_quantile_domination (steps i)).2
    rw [hc2 i, hkap i] at hstep
    exact hstep
  have hsum := hcSumFinRatQ_le_of_pointwise hpw
  exact RatQ.le_of_eqv_right
    (hcSumFinRatQ_scale_left (RatQ.mul c2 (adaptiveOverheadFactor kappa)) (fun i => (steps i).dNom))
    hsum

/-- P4 Zero-Estimation-Error Oracle Recovery: When `eps ≈ 0` and `kappa ≈ 0`, the adaptive
    empirical tracker coincides exactly with the oracle threshold `qStar + dNom` with factor `1`. -/
theorem p4_zero_error_recovers_oracle (P : EmpiricalStepParams)
    (heps0 : RatQ.eqv P.eps RatQ.zero) (hkap0 : RatQ.eqv P.kappa RatQ.zero) :
    RatQ.eqv (empiricalThreshold P.qHat P.dNom P.eps) (RatQ.add P.qStar P.dNom) ∧
    RatQ.eqv (adaptiveOverheadFactor P.kappa) RatQ.one := by
  have hqlo : RatQ.le P.qStar P.qHat :=
    RatQ.le_of_eqv_left
      (RatQ.eqv_trans (hcSub_eqv_congr (RatQ.eqv_refl P.qStar) heps0) (RatQ.add_zero_eqv P.qStar))
      P.qHat_lo
  have hqhi : RatQ.le P.qHat P.qStar :=
    RatQ.le_of_eqv_right
      (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl P.qStar) heps0) (RatQ.add_zero_eqv P.qStar))
      P.qHat_hi
  have hqeq : RatQ.eqv P.qHat P.qStar := RatQ.le_antisymm_eqv hqhi hqlo
  have hdeff : RatQ.eqv (effectiveInflation P.dNom P.eps) P.dNom :=
    RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl P.dNom) heps0) (RatQ.add_zero_eqv P.dNom)
  have hth : RatQ.eqv (empiricalThreshold P.qHat P.dNom P.eps) (RatQ.add P.qStar P.dNom) :=
    RatQ.add_eqv_congr hqeq hdeff
  have hfac : RatQ.eqv (adaptiveOverheadFactor P.kappa) RatQ.one :=
    RatQ.eqv_trans
      (RatQ.add_eqv_congr (RatQ.eqv_refl RatQ.one)
        (RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.ofInt 2)) hkap0)
          (hcMul_zero_eqv (RatQ.ofInt 2))))
      (RatQ.add_zero_eqv RatQ.one)
  exact ⟨hth, hfac⟩

end HardConformalCert.Proofs
