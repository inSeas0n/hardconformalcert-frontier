/-
  HardConformalCert.Proofs.PriceTrichotomy — Pillar P3 Proofs (HC05, HC06, HC07, HC08, W2, W3)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import HardConformalCert.Spec.PriceTrichotomy

namespace HardConformalCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open HardConformalCert.Core
open HardConformalCert.Spec

/-- P3 (`HC05`): Exact algebraic trichotomy separation for `T = r^6` (`r >= 7`):
    `0 < 6(r - 1) < r^2 = T^{1/3} < r^3 = T^{1/2}`. -/
theorem hc05_algebraic_trichotomy_separation (r : RatQ) (hr : RatQ.le (RatQ.ofInt 7) r) :
    TrichotomySeparationSpec r := by
  have hr_gt_1 : RatQ.lt RatQ.one r :=
    RatQ.lt_of_lt_of_le (by decide : RatQ.lt RatQ.one (RatQ.ofInt 7)) hr
  have hr_pos : RatQ.lt RatQ.zero r :=
    hcLt_trans (by decide : RatQ.lt RatQ.zero RatQ.one) hr_gt_1
  have hr_sub_1_pos : RatQ.lt RatQ.zero (RatQ.sub r RatQ.one) :=
    (hcZero_lt_sub_iff_lt RatQ.one r).mpr hr_gt_1
  -- Part 1: 0 < 6 * (r - 1)
  have h1 : RatQ.lt RatQ.zero (RatQ.mul (RatQ.ofInt 6) (RatQ.sub r RatQ.one)) :=
    RatQ.mul_pos (by decide : RatQ.lt RatQ.zero (RatQ.ofInt 6)) hr_sub_1_pos
  -- Part 2: 6 * (r - 1) < r * r via exact gap `r * (r - 6) + 6 > 0`
  have hr_gt_6 : RatQ.lt (RatQ.ofInt 6) r :=
    RatQ.lt_of_lt_of_le (by decide : RatQ.lt (RatQ.ofInt 6) (RatQ.ofInt 7)) hr
  have hr_sub_6_pos : RatQ.lt RatQ.zero (RatQ.sub r (RatQ.ofInt 6)) :=
    (hcZero_lt_sub_iff_lt (RatQ.ofInt 6) r).mpr hr_gt_6
  have hgap_pos : RatQ.lt RatQ.zero (RatQ.add (RatQ.mul r (RatQ.sub r (RatQ.ofInt 6))) (RatQ.ofInt 6)) := by
    have hprod := RatQ.mul_pos hr_pos hr_sub_6_pos
    exact hcLt_trans hprod
      (RatQ.lt_add_of_pos_right _ (RatQ.ofInt 6) (by decide : RatQ.lt RatQ.zero (RatQ.ofInt 6)))
  have hgap_eq : RatQ.eqv
      (RatQ.add (RatQ.mul (RatQ.ofInt 6) (RatQ.sub r RatQ.one))
                (RatQ.add (RatQ.mul r (RatQ.sub r (RatQ.ofInt 6))) (RatQ.ofInt 6)))
      (RatQ.mul r r) := by
    have ha : RatQ.eqv (RatQ.mul (RatQ.ofInt 6) (RatQ.sub r RatQ.one))
                       (RatQ.sub (RatQ.mul (RatQ.ofInt 6) r) (RatQ.ofInt 6)) :=
      RatQ.eqv_trans (hcMul_sub_eqv (RatQ.ofInt 6) r RatQ.one)
        (hcSub_eqv_congr (RatQ.eqv_refl _) (RatQ.mul_one_eqv (RatQ.ofInt 6)))
    have hb : RatQ.eqv (RatQ.mul r (RatQ.sub r (RatQ.ofInt 6)))
                       (RatQ.sub (RatQ.mul r r) (RatQ.mul (RatQ.ofInt 6) r)) :=
      RatQ.eqv_trans (hcMul_sub_eqv r r (RatQ.ofInt 6))
        (hcSub_eqv_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv r (RatQ.ofInt 6)))
    -- (6r - 6) + ((r^2 - 6r) + 6) ≈ ((6r - 6) + 6) + (r^2 - 6r) ≈ 6r + (r^2 - 6r) ≈ r^2
    let s6r := RatQ.mul (RatQ.ofInt 6) r
    let rr := RatQ.mul r r
    have hstep1 : RatQ.eqv
        (RatQ.add (RatQ.mul (RatQ.ofInt 6) (RatQ.sub r RatQ.one))
                  (RatQ.add (RatQ.mul r (RatQ.sub r (RatQ.ofInt 6))) (RatQ.ofInt 6)))
        (RatQ.add (RatQ.sub s6r (RatQ.ofInt 6))
                  (RatQ.add (RatQ.ofInt 6) (RatQ.sub rr s6r))) :=
      RatQ.add_eqv_congr ha
        (RatQ.eqv_trans (RatQ.add_eqv_congr hb (RatQ.eqv_refl (RatQ.ofInt 6)))
          (RatQ.add_comm_eqv (RatQ.sub rr s6r) (RatQ.ofInt 6)))
    have hstep2 : RatQ.eqv
        (RatQ.add (RatQ.sub s6r (RatQ.ofInt 6))
                  (RatQ.add (RatQ.ofInt 6) (RatQ.sub rr s6r)))
        (RatQ.add (RatQ.add (RatQ.sub s6r (RatQ.ofInt 6)) (RatQ.ofInt 6)) (RatQ.sub rr s6r)) :=
      RatQ.eqv_symm (RatQ.add_assoc_eqv _ (RatQ.ofInt 6) _)
    have hstep3 : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.sub s6r (RatQ.ofInt 6)) (RatQ.ofInt 6)) (RatQ.sub rr s6r))
        (RatQ.add s6r (RatQ.sub rr s6r)) :=
      RatQ.add_eqv_congr (hcSub_add_cancel_eqv s6r (RatQ.ofInt 6)) (RatQ.eqv_refl _)
    have hstep4 : RatQ.eqv (RatQ.add s6r (RatQ.sub rr s6r)) rr :=
      RatQ.eqv_trans (RatQ.add_comm_eqv s6r (RatQ.sub rr s6r)) (hcSub_add_cancel_eqv rr s6r)
    exact RatQ.eqv_trans hstep1 (RatQ.eqv_trans hstep2 (RatQ.eqv_trans hstep3 hstep4))
  have h2 : RatQ.lt (RatQ.mul (RatQ.ofInt 6) (RatQ.sub r RatQ.one)) (RatQ.mul r r) :=
    hcLt_of_eqv_right hgap_eq
      (RatQ.lt_add_of_pos_right (RatQ.mul (RatQ.ofInt 6) (RatQ.sub r RatQ.one)) _ hgap_pos)
  -- Part 3: r^2 < r^3 via `r^2 * 1 < r^2 * r`
  have hrr_pos : RatQ.lt RatQ.zero (RatQ.mul r r) := RatQ.mul_pos hr_pos hr_pos
  have h3 : RatQ.lt (RatQ.mul r r) (RatQ.mul (RatQ.mul r r) r) :=
    hcLt_of_eqv_left (RatQ.mul_one_eqv (RatQ.mul r r)) (hcMul_lt_mul_of_pos_left hr_gt_1 hrr_pos)
  exact ⟨h1, h2, h3⟩

/-- P3 Exact Root Identities at `T = r^6`: `(r^2)^3 = T` and `(r^3)^2 = T`. -/
theorem hc05_trichotomy_r6_horizon_roots (r : RatQ) :
    RatQ.eqv (hcCube (uniformScale r)) (hcPow6 r) ∧
    RatQ.eqv (RatQ.sq (hindsightScale r)) (hcPow6 r) := by
  unfold hcCube hcPow6 uniformScale hindsightScale RatQ.sq
  refine ⟨?_, RatQ.eqv_refl _⟩
  -- ((r*r) * (r*r)) * (r*r) ≈ ((r*r)*r) * ((r*r)*r)
  have h1 : RatQ.eqv (RatQ.mul (RatQ.mul r r) (RatQ.mul r r))
                     (RatQ.mul (RatQ.mul (RatQ.mul r r) r) r) :=
    RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.mul r r) r r)
  have h2 : RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.mul r r) (RatQ.mul r r)) (RatQ.mul r r))
                     (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.mul r r) r) r) (RatQ.mul r r)) :=
    RatQ.mul_eqv_congr h1 (RatQ.eqv_refl (RatQ.mul r r))
  have h3 : RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.mul r r) r) r) (RatQ.mul r r))
                     (RatQ.mul (RatQ.mul (RatQ.mul r r) r) (RatQ.mul r (RatQ.mul r r))) :=
    RatQ.mul_assoc_eqv (RatQ.mul (RatQ.mul r r) r) r (RatQ.mul r r)
  have h4 : RatQ.eqv (RatQ.mul r (RatQ.mul r r)) (RatQ.mul (RatQ.mul r r) r) :=
    RatQ.mul_comm_eqv r (RatQ.mul r r)
  exact RatQ.eqv_trans h2
    (RatQ.eqv_trans h3 (RatQ.mul_eqv_congr (RatQ.eqv_refl _) h4))

/-- P3 (`HC06`): Exact uniform-vs-hindsight divergence ratio:
    for `u = T^{1/6} > 1`, `u^2 < u^3`, `u^3 / u^2 = u`, and `u^3 / u^2 > 1`. -/
theorem hc06_uniform_vs_hindsight_ratio (u : RatQ) (hu : RatQ.lt RatQ.one u) :
    let u2 := RatQ.sq u
    let u3 := hcCube u
    have hu_pos : RatQ.lt RatQ.zero u := hcLt_trans (by decide : RatQ.lt RatQ.zero RatQ.one) hu
    have hu2_pos : RatQ.lt RatQ.zero u2 := RatQ.mul_pos hu_pos hu_pos
    RatQ.lt u2 u3 ∧
    RatQ.eqv (RatQ.divPos u3 u2 hu2_pos) u ∧
    RatQ.lt RatQ.one (RatQ.divPos u3 u2 hu2_pos) := by
  have hu_pos : RatQ.lt RatQ.zero u := hcLt_trans (by decide : RatQ.lt RatQ.zero RatQ.one) hu
  have hu2_pos : RatQ.lt RatQ.zero (RatQ.sq u) := RatQ.mul_pos hu_pos hu_pos
  have hlt : RatQ.lt (RatQ.sq u) (hcCube u) :=
    hcLt_of_eqv_left (RatQ.mul_one_eqv (RatQ.sq u)) (hcMul_lt_mul_of_pos_left hu hu2_pos)
  have hcomm : RatQ.eqv (hcCube u) (RatQ.mul u (RatQ.sq u)) :=
    RatQ.mul_comm_eqv (RatQ.sq u) u
  have hdiv : RatQ.eqv (RatQ.divPos (hcCube u) (RatQ.sq u) hu2_pos) u := by
    have h1 : RatQ.eqv (RatQ.divPos (hcCube u) (RatQ.sq u) hu2_pos)
                       (RatQ.divPos (RatQ.mul u (RatQ.sq u)) (RatQ.sq u) hu2_pos) := by
      show ((hcCube u).num * ((RatQ.sq u).den : Int)) * (((RatQ.mul u (RatQ.sq u)).den * (RatQ.sq u).num.toNat : Nat) : Int) =
           ((RatQ.mul u (RatQ.sq u)).num * ((RatQ.sq u).den : Int)) * (((hcCube u).den * (RatQ.sq u).num.toNat : Nat) : Int)
      rw [Int.natCast_mul, Int.natCast_mul]
      have hcomm' : (hcCube u).num * ((RatQ.mul u (RatQ.sq u)).den : Int) =
                    (RatQ.mul u (RatQ.sq u)).num * ((hcCube u).den : Int) := hcomm
      have hl : (hcCube u).num * ((RatQ.sq u).den : Int) *
                  (((RatQ.mul u (RatQ.sq u)).den : Int) * ((RatQ.sq u).num.toNat : Int)) =
                ((hcCube u).num * ((RatQ.mul u (RatQ.sq u)).den : Int)) *
                  (((RatQ.sq u).den : Int) * ((RatQ.sq u).num.toNat : Int)) :=
        RatQ.int_mul4 _ _ _ _
      have hr : (RatQ.mul u (RatQ.sq u)).num * ((RatQ.sq u).den : Int) *
                  (((hcCube u).den : Int) * ((RatQ.sq u).num.toNat : Int)) =
                ((RatQ.mul u (RatQ.sq u)).num * ((hcCube u).den : Int)) *
                  (((RatQ.sq u).den : Int) * ((RatQ.sq u).num.toNat : Int)) :=
        RatQ.int_mul4 _ _ _ _
      rw [hl, hr, hcomm']
    exact RatQ.eqv_trans h1 (hcDivPos_mul_cancel u (RatQ.sq u) hu2_pos)
  exact ⟨hlt, hdiv, hcLt_of_eqv_right (RatQ.eqv_symm hdiv) hu⟩

private theorem cube_eqv_congr {x y : RatQ} (h : RatQ.eqv x y) :
    RatQ.eqv (hcCube x) (hcCube y) :=
  RatQ.mul_eqv_congr (RatQ.mul_eqv_congr h h) h

private theorem two_mul_half_eqv (x : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.ofInt 2) (RatQ.half x)) x := by
  show (2 * x.num) * (x.den : Int) = x.num * ((1 * (2 * x.den) : Nat) : Int)
  rw [Nat.one_mul, Int.natCast_mul]
  show (2 * x.num) * (x.den : Int) = x.num * (2 * (x.den : Int))
  rw [Int.mul_assoc 2 x.num (x.den : Int), Int.mul_left_comm 2 x.num (x.den : Int)]

private theorem twenty_seven_a2_b_eqv (T v1 C delta : RatQ)
    (hT : RatQ.lt RatQ.zero T) (hd : RatQ.lt RatQ.zero delta) :
    let a := RatQ.half (RatQ.mul (RatQ.mul T v1) delta)
    let denPos : RatQ.lt RatQ.zero (RatQ.mul T (RatQ.sq delta)) :=
      RatQ.mul_pos hT (RatQ.mul_pos hd hd)
    let b := RatQ.divPos C (RatQ.mul T (RatQ.sq delta)) denPos
    RatQ.eqv
      (RatQ.mul (RatQ.ofInt 27) (RatQ.mul (RatQ.sq a) b))
      (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.mkQ 27 4) (RatQ.sq v1)) C) T) := by
  intro a denPos b
  -- Step 1: 4 * a^2 ≈ (2 * a)^2 ≈ (T * v1 * delta)^2 ≈ (T * v1^2) * (T * delta^2)
  have h2a : RatQ.eqv (RatQ.mul (RatQ.ofInt 2) a) (RatQ.mul (RatQ.mul T v1) delta) :=
    two_mul_half_eqv (RatQ.mul (RatQ.mul T v1) delta)
  have h4a2_1 : RatQ.eqv (RatQ.mul (RatQ.ofInt 4) (RatQ.sq a))
                         (RatQ.sq (RatQ.mul (RatQ.ofInt 2) a)) := by
    show (4 * (a.num * a.num)) * (((1 * a.den) * (1 * a.den) : Nat) : Int) =
         ((2 * a.num) * (2 * a.num)) * ((1 * (a.den * a.den) : Nat) : Int)
    rw [Nat.one_mul, Nat.one_mul, RatQ.int_mul4 2 a.num 2 a.num]
    rfl
  have h4a2_2 : RatQ.eqv (RatQ.sq (RatQ.mul (RatQ.ofInt 2) a))
                         (RatQ.sq (RatQ.mul (RatQ.mul T v1) delta)) :=
    RatQ.mul_eqv_congr h2a h2a
  have hsq_rearr : RatQ.eqv
      (RatQ.sq (RatQ.mul (RatQ.mul T v1) delta))
      (RatQ.mul (RatQ.mul (RatQ.sq v1) T) (RatQ.mul T (RatQ.sq delta))) := by
    show (((T.num * v1.num) * delta.num) * ((T.num * v1.num) * delta.num)) *
           ((((v1.den * v1.den) * T.den) * (T.den * (delta.den * delta.den)) : Nat) : Int) =
         (((v1.num * v1.num) * T.num) * (T.num * (delta.num * delta.num))) *
           ((((T.den * v1.den) * delta.den) * ((T.den * v1.den) * delta.den) : Nat) : Int)
    have hnum : ((T.num * v1.num) * delta.num) * ((T.num * v1.num) * delta.num) =
                ((v1.num * v1.num) * T.num) * (T.num * (delta.num * delta.num)) := by
      rw [RatQ.int_mul4 (T.num * v1.num) delta.num (T.num * v1.num) delta.num,
          RatQ.int_mul4 T.num v1.num T.num v1.num,
          Int.mul_comm (T.num * T.num) (v1.num * v1.num),
          Int.mul_assoc (v1.num * v1.num) (T.num * T.num) (delta.num * delta.num),
          Int.mul_assoc T.num T.num (delta.num * delta.num),
          ← Int.mul_assoc (v1.num * v1.num) T.num (T.num * (delta.num * delta.num))]
    have hden : ((T.den * v1.den) * delta.den) * ((T.den * v1.den) * delta.den) =
                ((v1.den * v1.den) * T.den) * (T.den * (delta.den * delta.den)) := by
      rw [Nat.mul_assoc (T.den * v1.den) delta.den ((T.den * v1.den) * delta.den),
          Nat.mul_left_comm delta.den (T.den * v1.den) delta.den,
          ← Nat.mul_assoc (T.den * v1.den) (T.den * v1.den) (delta.den * delta.den)]
      have htv : (T.den * v1.den) * (T.den * v1.den) = (v1.den * v1.den) * (T.den * T.den) := by
        rw [Nat.mul_assoc T.den v1.den (T.den * v1.den),
            Nat.mul_left_comm v1.den T.den v1.den,
            ← Nat.mul_assoc T.den T.den (v1.den * v1.den),
            Nat.mul_comm (T.den * T.den) (v1.den * v1.den)]
      rw [htv, Nat.mul_assoc (v1.den * v1.den) (T.den * T.den) (delta.den * delta.den),
          Nat.mul_assoc T.den T.den (delta.den * delta.den),
          ← Nat.mul_assoc (v1.den * v1.den) T.den (T.den * (delta.den * delta.den))]
    rw [hnum, hden]
  have h4a2 : RatQ.eqv (RatQ.mul (RatQ.ofInt 4) (RatQ.sq a))
                       (RatQ.mul (RatQ.mul (RatQ.sq v1) T) (RatQ.mul T (RatQ.sq delta))) :=
    RatQ.eqv_trans h4a2_1 (RatQ.eqv_trans h4a2_2 hsq_rearr)
  -- Step 2: 4 * a^2 * b ≈ (v1^2 * T) * ((T * delta^2) * b) ≈ (v1^2 * T) * C ≈ (v1^2 * C) * T
  have hcancel : RatQ.eqv (RatQ.mul (RatQ.mul T (RatQ.sq delta)) b) C :=
    RatQ.eqv_trans (RatQ.mul_comm_eqv _ b) (hcMul_divPos_cancel C (RatQ.mul T (RatQ.sq delta)) denPos)
  have h4a2b : RatQ.eqv (RatQ.mul (RatQ.ofInt 4) (RatQ.mul (RatQ.sq a) b))
                        (RatQ.mul (RatQ.mul (RatQ.sq v1) C) T) := by
    have t1 := RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.ofInt 4) (RatQ.sq a) b)
    have t2 := RatQ.mul_eqv_congr h4a2 (RatQ.eqv_refl b)
    have t3 := RatQ.mul_assoc_eqv (RatQ.mul (RatQ.sq v1) T) (RatQ.mul T (RatQ.sq delta)) b
    have t4 := RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.mul (RatQ.sq v1) T)) hcancel
    have t5 : RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.sq v1) T) C)
                       (RatQ.mul (RatQ.mul (RatQ.sq v1) C) T) :=
      RatQ.eqv_trans (RatQ.mul_assoc_eqv (RatQ.sq v1) T C)
        (RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv T C))
          (RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.sq v1) C T)))
    exact RatQ.eqv_trans t1 (RatQ.eqv_trans t2 (RatQ.eqv_trans t3 (RatQ.eqv_trans t4 t5)))
  -- Step 3: Multiply by 27/4: `(27/4) * (4 * (a^2 * b)) ≈ 27 * (a^2 * b)`
  have h27_4_mul_4 : RatQ.eqv (RatQ.mul (RatQ.mkQ 27 4) (RatQ.ofInt 4)) (RatQ.ofInt 27) := by
    decide
  have hLHS : RatQ.eqv
      (RatQ.mul (RatQ.ofInt 27) (RatQ.mul (RatQ.sq a) b))
      (RatQ.mul (RatQ.mkQ 27 4) (RatQ.mul (RatQ.ofInt 4) (RatQ.mul (RatQ.sq a) b))) :=
    RatQ.eqv_symm
      (RatQ.eqv_trans
        (RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.mkQ 27 4) (RatQ.ofInt 4) (RatQ.mul (RatQ.sq a) b)))
        (RatQ.mul_eqv_congr h27_4_mul_4 (RatQ.eqv_refl _)))
  have hMid : RatQ.eqv
      (RatQ.mul (RatQ.mkQ 27 4) (RatQ.mul (RatQ.ofInt 4) (RatQ.mul (RatQ.sq a) b)))
      (RatQ.mul (RatQ.mkQ 27 4) (RatQ.mul (RatQ.mul (RatQ.sq v1) C) T)) :=
    RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.mkQ 27 4)) h4a2b
  have hRHS : RatQ.eqv
      (RatQ.mul (RatQ.mkQ 27 4) (RatQ.mul (RatQ.mul (RatQ.sq v1) C) T))
      (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.mkQ 27 4) (RatQ.sq v1)) C) T) :=
    RatQ.eqv_trans
      (RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.mkQ 27 4) (RatQ.mul (RatQ.sq v1) C) T))
      (RatQ.mul_eqv_congr
        (RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.mkQ 27 4) (RatQ.sq v1) C))
        (RatQ.eqv_refl T))
  exact RatQ.eqv_trans hLHS (RatQ.eqv_trans hMid hRHS)

/-- P3 (`HC07`): Exact rational 3-term AM-GM uniform-regime lower bound (`Omega(T^{1/3})`):
    `(T * v1 * delta + C / (T * delta^2))^3 >= (27/4) * v1^2 * C * T`. -/
theorem hc07_uniform_omega_t_third_lower_bound
    (T v1 C delta : RatQ)
    (hT : RatQ.lt RatQ.zero T) (hv1 : RatQ.lt RatQ.zero v1)
    (hC : RatQ.lt RatQ.zero C) (hd : RatQ.lt RatQ.zero delta) :
    UniformAmGmLowerBoundSpec T v1 C (uniformTradeoffCost T v1 C delta hT hd) := by
  let a := RatQ.half (RatQ.mul (RatQ.mul T v1) delta)
  let denPos : RatQ.lt RatQ.zero (RatQ.mul T (RatQ.sq delta)) :=
    RatQ.mul_pos hT (RatQ.mul_pos hd hd)
  let b := RatQ.divPos C (RatQ.mul T (RatQ.sq delta)) denPos
  have ha_nn : RatQ.le RatQ.zero a :=
    RatQ.half_nonneg (RatQ.le_of_lt (RatQ.mul_pos (RatQ.mul_pos hT hv1) hd))
  have hb_nn : RatQ.le RatQ.zero b :=
    RatQ.divPos_nonneg (RatQ.le_of_lt hC) denPos
  have hamgm := hcRat_three_term_amgm ha_nn hb_nn
  have hcost_eq : RatQ.eqv (RatQ.add (RatQ.mul (RatQ.ofInt 2) a) b)
                           (uniformTradeoffCost T v1 C delta hT hd) :=
    RatQ.add_eqv_congr (two_mul_half_eqv (RatQ.mul (RatQ.mul T v1) delta)) (RatQ.eqv_refl b)
  have hcube_eq := cube_eqv_congr hcost_eq
  have hlhs_eq := twenty_seven_a2_b_eqv T v1 C delta hT hd
  exact RatQ.le_congr hlhs_eq hcube_eq hamgm

/-- P3 (`HC07` Tightness): At the balanced inflation `a ≈ b` (i.e. `T^2 * v1 * delta^3 = 2 * C`),
    the 3-term AM-GM uniform lower bound is attained with exact equality. -/
theorem hc07_uniform_amgm_tightness_at_balance
    (T v1 C delta : RatQ)
    (hT : RatQ.lt RatQ.zero T) (hd : RatQ.lt RatQ.zero delta)
    (hbal : RatQ.eqv
      (RatQ.half (RatQ.mul (RatQ.mul T v1) delta))
      (RatQ.divPos C (RatQ.mul T (RatQ.sq delta)) (RatQ.mul_pos hT (RatQ.mul_pos hd hd)))) :
    RatQ.eqv
      (hcCube (uniformTradeoffCost T v1 C delta hT hd))
      (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.mkQ 27 4) (RatQ.sq v1)) C) T) := by
  let a := RatQ.half (RatQ.mul (RatQ.mul T v1) delta)
  let denPos : RatQ.lt RatQ.zero (RatQ.mul T (RatQ.sq delta)) :=
    RatQ.mul_pos hT (RatQ.mul_pos hd hd)
  let b := RatQ.divPos C (RatQ.mul T (RatQ.sq delta)) denPos
  have hcost_eq : RatQ.eqv (uniformTradeoffCost T v1 C delta hT hd)
                           (RatQ.mul (RatQ.ofInt 3) a) := by
    have h1 : RatQ.eqv (uniformTradeoffCost T v1 C delta hT hd)
                       (RatQ.add (RatQ.mul (RatQ.ofInt 2) a) b) :=
      RatQ.add_eqv_congr (RatQ.eqv_symm (two_mul_half_eqv _)) (RatQ.eqv_refl b)
    have h2 : RatQ.eqv (RatQ.add (RatQ.mul (RatQ.ofInt 2) a) b)
                       (RatQ.add (RatQ.mul (RatQ.ofInt 2) a) (RatQ.mul RatQ.one a)) :=
      RatQ.add_eqv_congr (RatQ.eqv_refl _)
        (RatQ.eqv_trans (RatQ.eqv_symm hbal) (RatQ.eqv_symm (RatQ.one_mul_eqv a)))
    have h3 : RatQ.eqv (RatQ.add (RatQ.mul (RatQ.ofInt 2) a) (RatQ.mul RatQ.one a))
                       (RatQ.mul (RatQ.ofInt 3) a) :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_mul_eqv (RatQ.ofInt 2) RatQ.one a))
        (RatQ.mul_eqv_congr (by decide : RatQ.eqv (RatQ.add (RatQ.ofInt 2) RatQ.one) (RatQ.ofInt 3))
          (RatQ.eqv_refl a))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)
  have h3a_cube : RatQ.eqv (hcCube (RatQ.mul (RatQ.ofInt 3) a))
                           (RatQ.mul (RatQ.ofInt 27) (RatQ.mul (RatQ.sq a) a)) := by
    show (((3 * a.num) * (3 * a.num)) * (3 * a.num)) * ((1 * ((a.den * a.den) * a.den) : Nat) : Int) =
         (27 * ((a.num * a.num) * a.num)) * ((((1 * a.den) * (1 * a.den)) * (1 * a.den) : Nat) : Int)
    rw [Nat.one_mul, Nat.one_mul, RatQ.int_mul4 3 a.num 3 a.num,
        RatQ.int_mul4 (3 * 3) (a.num * a.num) 3 a.num]
    rfl
  have h27ab : RatQ.eqv (RatQ.mul (RatQ.ofInt 27) (RatQ.mul (RatQ.sq a) a))
                        (RatQ.mul (RatQ.ofInt 27) (RatQ.mul (RatQ.sq a) b)) :=
    RatQ.mul_eqv_congr (RatQ.eqv_refl _) (RatQ.mul_eqv_congr (RatQ.eqv_refl _) hbal)
  exact RatQ.eqv_trans (cube_eqv_congr hcost_eq)
    (RatQ.eqv_trans h3a_cube (RatQ.eqv_trans h27ab (twenty_seven_a2_b_eqv T v1 C delta hT hd)))

private theorem four_u_v_eqv (T v1 K delta : RatQ) (hd : RatQ.lt RatQ.zero delta) :
    let u := RatQ.mul (RatQ.mul T v1) delta
    let v := RatQ.divPos K delta hd
    RatQ.eqv
      (RatQ.mul (RatQ.ofInt 4) (RatQ.mul u v))
      (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.ofInt 4) v1) K) T) := by
  intro u v
  have hdv : RatQ.eqv (RatQ.mul delta v) K :=
    RatQ.eqv_trans (RatQ.mul_comm_eqv delta v) (hcMul_divPos_cancel K delta hd)
  have huv : RatQ.eqv (RatQ.mul u v) (RatQ.mul (RatQ.mul T v1) K) :=
    RatQ.eqv_trans (RatQ.mul_assoc_eqv (RatQ.mul T v1) delta v)
      (RatQ.mul_eqv_congr (RatQ.eqv_refl _) hdv)
  have hrearr : RatQ.eqv (RatQ.mul (RatQ.ofInt 4) (RatQ.mul (RatQ.mul T v1) K))
                         (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.ofInt 4) v1) K) T) := by
    have h1 : RatQ.eqv (RatQ.mul (RatQ.mul T v1) K) (RatQ.mul (RatQ.mul v1 K) T) :=
      RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.mul_comm_eqv T v1) (RatQ.eqv_refl K))
        (RatQ.eqv_trans (RatQ.mul_assoc_eqv v1 T K)
          (RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl v1) (RatQ.mul_comm_eqv T K))
            (RatQ.eqv_symm (RatQ.mul_assoc_eqv v1 K T))))
    have h2 := RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.ofInt 4)) h1
    have h3 : RatQ.eqv (RatQ.mul (RatQ.ofInt 4) (RatQ.mul (RatQ.mul v1 K) T))
                       (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.ofInt 4) v1) K) T) :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.ofInt 4) (RatQ.mul v1 K) T))
        (RatQ.mul_eqv_congr (RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.ofInt 4) v1 K)) (RatQ.eqv_refl T))
    exact RatQ.eqv_trans h2 h3
  exact RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.ofInt 4)) huv) hrearr

/-- P3 (`HC08`): Exact rational 2-term AM-GM hindsight-regime lower bound (`Omega(sqrt(T))`):
    `(T * v1 * delta + K / delta)^2 >= 4 * v1 * K * T`. -/
theorem hc08_hindsight_omega_sqrt_t_lower_bound
    (T v1 K delta : RatQ) (hd : RatQ.lt RatQ.zero delta) :
    HindsightAmGmLowerBoundSpec T v1 K (hindsightTradeoffCost T v1 K delta hd) := by
  let u := RatQ.mul (RatQ.mul T v1) delta
  let v := RatQ.divPos K delta hd
  have hamgm := hcRat_two_term_amgm u v
  exact RatQ.le_of_eqv_left (four_u_v_eqv T v1 K delta hd) hamgm

/-- P3 (`HC08` Tightness): At balanced inflation `T * v1 * delta = K / delta`,
    the 2-term AM-GM hindsight lower bound is attained with exact equality. -/
theorem hc08_hindsight_amgm_tightness_at_balance
    (T v1 K delta : RatQ) (hd : RatQ.lt RatQ.zero delta)
    (hbal : RatQ.eqv (RatQ.mul (RatQ.mul T v1) delta) (RatQ.divPos K delta hd)) :
    RatQ.eqv
      (RatQ.sq (hindsightTradeoffCost T v1 K delta hd))
      (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.ofInt 4) v1) K) T) := by
  let u := RatQ.mul (RatQ.mul T v1) delta
  let v := RatQ.divPos K delta hd
  have hsum : RatQ.eqv (RatQ.add u v) (RatQ.mul (RatQ.ofInt 2) u) := by
    have h1 := RatQ.add_eqv_congr (RatQ.eqv_refl u) (RatQ.eqv_symm hbal)
    have h2 : RatQ.eqv (RatQ.add u u) (RatQ.mul (RatQ.ofInt 2) u) :=
      RatQ.eqv_trans
        (RatQ.add_eqv_congr (RatQ.eqv_symm (RatQ.one_mul_eqv u)) (RatQ.eqv_symm (RatQ.one_mul_eqv u)))
        (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_mul_eqv RatQ.one RatQ.one u))
          (RatQ.mul_eqv_congr (by decide : RatQ.eqv (RatQ.add RatQ.one RatQ.one) (RatQ.ofInt 2))
            (RatQ.eqv_refl u)))
    exact RatQ.eqv_trans h1 h2
  have hsq : RatQ.eqv (RatQ.sq (RatQ.mul (RatQ.ofInt 2) u))
                      (RatQ.mul (RatQ.ofInt 4) (RatQ.mul u u)) := by
    show ((2 * u.num) * (2 * u.num)) * ((1 * (u.den * u.den) : Nat) : Int) =
         (4 * (u.num * u.num)) * (((1 * u.den) * (1 * u.den) : Nat) : Int)
    rw [Nat.one_mul, Nat.one_mul, RatQ.int_mul4 2 u.num 2 u.num]
    rfl
  have h4uv : RatQ.eqv (RatQ.mul (RatQ.ofInt 4) (RatQ.mul u u))
                       (RatQ.mul (RatQ.ofInt 4) (RatQ.mul u v)) :=
    RatQ.mul_eqv_congr (RatQ.eqv_refl _) (RatQ.mul_eqv_congr (RatQ.eqv_refl u) hbal)
  exact RatQ.eqv_trans (RatQ.mul_eqv_congr hsum hsum)
    (RatQ.eqv_trans hsq (RatQ.eqv_trans h4uv (four_u_v_eqv T v1 K delta hd)))

/-- P3 (`W2` Witness at `r = 8`, `T = 262,144`): `42 < 64 < 512`. -/
theorem p3_w2_trichotomy_r8_witness :
    RatQ.eqv w2LogUpper (RatQ.ofInt 42) ∧
    RatQ.eqv w2TThird (RatQ.ofInt 64) ∧
    RatQ.eqv w2THalf (RatQ.ofInt 512) ∧
    RatQ.eqv w2HorizonT (RatQ.ofInt 262144) ∧
    TrichotomySeparationSpec w2R :=
  ⟨by decide, by decide, by decide, by decide,
   hc05_algebraic_trichotomy_separation w2R (by decide)⟩

/-- P3 (`W3` Tightness Witness): `12^3 = 1728 = (27/4)*32*8` and `8^2 = 64 = 4*4*4`. -/
theorem p3_w3_amgm_tightness_witness :
    RatQ.eqv w3CostUnif (RatQ.ofInt 12) ∧
    RatQ.eqv (hcCube w3CostUnif) (RatQ.ofInt 1728) ∧
    UniformAmGmLowerBoundSpec w3Tu w3V1 w3Cu w3CostUnif ∧
    RatQ.eqv w3CostHind (RatQ.ofInt 8) ∧
    RatQ.eqv (RatQ.sq w3CostHind) (RatQ.ofInt 64) ∧
    HindsightAmGmLowerBoundSpec w3Th w3V1 w3Kh w3CostHind :=
  ⟨by decide, by decide, by unfold UniformAmGmLowerBoundSpec; decide,
   by decide, by decide, by unfold HindsightAmGmLowerBoundSpec; decide⟩

end HardConformalCert.Proofs
