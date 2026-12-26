/-
  HardConformalCert.Core — Tier-2 Shared Ordered-Rational, FinSum & AM-GM Algebra
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCoreSingle.lean v2.0.0 (`RatQ`, `LinAlg`, `FinSum`, `RatInterval`, `WireJson`)
  with zero duplicate canon definitions.
-/
import Vendor.ConstellationCoreSingle

namespace HardConformalCert.Core

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.FinSum
open ConstellationCore.RatInterval

/-! ### 1. Power Helpers & Constructive `RatQ` Subtraction / Order Bridges -/

/-- Rational cube `x^3 = (x * x) * x`. -/
def hcCube (x : RatQ) : RatQ := RatQ.mul (RatQ.mul x x) x

/-- Rational sixth power `r^6 = r^3 * r^3`. -/
def hcPow6 (r : RatQ) : RatQ := RatQ.mul (hcCube r) (hcCube r)

theorem hcNeg_eqv_congr {a b : RatQ} (h : RatQ.eqv a b) :
    RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem hcSub_eqv_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.sub a c) (RatQ.sub b d) :=
  RatQ.add_eqv_congr hab (hcNeg_eqv_congr hcd)

theorem hcSub_le_sub {a b c d : RatQ} (hab : RatQ.le a b) (hdc : RatQ.le d c) :
    RatQ.le (RatQ.sub a c) (RatQ.sub b d) :=
  RatQ.add_le_add hab (RatQ.neg_le_neg hdc)

theorem hcAdd_le_add_left {a b : RatQ} (c : RatQ) (h : RatQ.le a b) :
    RatQ.le (RatQ.add c a) (RatQ.add c b) :=
  RatQ.add_le_add (RatQ.le_refl c) h

theorem hcAdd_le_add_right {a b : RatQ} (c : RatQ) (h : RatQ.le a b) :
    RatQ.le (RatQ.add a c) (RatQ.add b c) :=
  RatQ.add_le_add h (RatQ.le_refl c)

theorem hcAdd_neg_eqv_zero (a : RatQ) : RatQ.eqv (RatQ.add a (RatQ.neg a)) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       (0 : Int) * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem hcSub_self_eqv_zero (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero :=
  hcAdd_neg_eqv_zero a

theorem hcSub_add_cancel_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub a b) b) a := by
  have h1 : RatQ.eqv (RatQ.add (RatQ.add a (RatQ.neg b)) b)
                     (RatQ.add a (RatQ.add (RatQ.neg b) b)) :=
    RatQ.add_assoc_eqv a (RatQ.neg b) b
  have h2 : RatQ.eqv (RatQ.add (RatQ.neg b) b) RatQ.zero :=
    RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg b) b) (hcAdd_neg_eqv_zero b)
  exact RatQ.eqv_trans h1
    (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl a) h2) (RatQ.add_zero_eqv a))

theorem hcAdd_sub_cancel_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.sub (RatQ.add a b) b) a := by
  have h1 : RatQ.eqv (RatQ.add (RatQ.add a b) (RatQ.neg b))
                     (RatQ.add a (RatQ.add b (RatQ.neg b))) :=
    RatQ.add_assoc_eqv a b (RatQ.neg b)
  exact RatQ.eqv_trans h1
    (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl a) (hcAdd_neg_eqv_zero b))
      (RatQ.add_zero_eqv a))

theorem hcSub_nonneg_iff_le (a b : RatQ) :
    RatQ.le RatQ.zero (RatQ.sub b a) ↔ RatQ.le a b := by
  rw [RatQ.zero_le_iff]
  show (0 : Int) ≤ b.num * (a.den : Int) + (-a.num) * (b.den : Int) ↔
       a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_nonneg

theorem hcSub_lt_zero_iff_lt (a b : RatQ) :
    RatQ.lt (RatQ.sub a b) RatQ.zero ↔ RatQ.lt a b := by
  show (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * ((1 : Nat) : Int) <
       (0 : Int) * ((a.den * b.den : Nat) : Int) ↔
       a.num * (b.den : Int) < b.num * (a.den : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul, ← Int.sub_eq_add_neg]
  constructor
  · intro h
    have h1 := Int.add_lt_add_right h (b.num * (a.den : Int))
    rw [Int.sub_add_cancel, Int.zero_add] at h1
    exact h1
  · intro h
    have h1 := Int.add_lt_add_right h (-(b.num * (a.den : Int)))
    rw [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
    exact h1

theorem hcZero_lt_sub_iff_lt (a b : RatQ) :
    RatQ.lt RatQ.zero (RatQ.sub b a) ↔ RatQ.lt a b := by
  show (0 : Int) * ((b.den * a.den : Nat) : Int) <
       (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * ((1 : Nat) : Int) ↔
       a.num * (b.den : Int) < b.num * (a.den : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul, ← Int.sub_eq_add_neg]
  constructor
  · intro h
    have h1 := Int.add_lt_add_right h (a.num * (b.den : Int))
    rw [Int.zero_add, Int.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_lt_add_right h (-(a.num * (b.den : Int)))
    rw [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
    exact h1

theorem hcLt_trans {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.lt b c) : RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (RatQ.le_of_lt hbc)

theorem hcLt_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hac : RatQ.lt a c) :
    RatQ.lt b c :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv (RatQ.eqv_symm hab)) hac

theorem hcLt_of_eqv_right {a b c : RatQ} (hbc : RatQ.eqv b c) (hab : RatQ.lt a b) :
    RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (RatQ.le_of_eqv hbc)

theorem hcMul_lt_mul_of_pos_left {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul c a) (RatQ.mul c b) := by
  have hcnum : (0 : Int) < c.num := RatQ.pos_num_of_zero_lt hc
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) <
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hcf : (0 : Int) < c.num * (c.den : Int) := RatQ.int_mul_pos hcnum (RatQ.den_int_pos c)
  have hm := Int.mul_lt_mul_of_pos_left h hcf
  have hlhs : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
              c.num * (c.den : Int) * (a.num * (b.den : Int)) :=
    RatQ.int_mul4 c.num a.num (c.den : Int) (b.den : Int)
  have hrhs : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
              c.num * (c.den : Int) * (b.num * (a.den : Int)) :=
    RatQ.int_mul4 c.num b.num (c.den : Int) (a.den : Int)
  rw [hlhs, hrhs]
  exact hm

theorem hcMul_lt_mul_of_pos_right {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul a c) (RatQ.mul b c) :=
  hcLt_of_eqv_left (RatQ.mul_comm_eqv c a)
    (hcLt_of_eqv_right (RatQ.mul_comm_eqv c b) (hcMul_lt_mul_of_pos_left h hc))

theorem hcMul_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = (0 : Int) * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem hcZero_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (hcMul_zero_eqv a)

theorem hcMul_neg_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem hcMul_sub_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) :=
  RatQ.eqv_trans (RatQ.mul_add_eqv a b (RatQ.neg c))
    (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.mul a b)) (hcMul_neg_eqv a c))

theorem hcSub_mul_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.sub a b) c)
    (RatQ.eqv_trans (hcMul_sub_eqv c a b)
      (hcSub_eqv_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)))

theorem hcOfNat_succ_eqv (k : Nat) :
    RatQ.eqv (RatQ.ofNat (k + 1)) (RatQ.add (RatQ.ofNat k) RatQ.one) := by
  show ((k + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int) =
       ((k : Int) * ((1 : Nat) : Int) + (1 : Int) * ((1 : Nat) : Int)) * ((1 : Nat) : Int)
  rw [Int.natCast_succ, Nat.mul_one, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]

theorem hcMul_divPos_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  have hbnum : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  show (a.num * (b.den : Int) * b.num) * (a.den : Int) =
       a.num * ((a.den * b.num.toNat * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hto]
  rw [Int.mul_assoc a.num (b.den : Int) b.num,
      Int.mul_assoc a.num ((b.den : Int) * b.num) (a.den : Int)]
  rw [Int.mul_comm (b.den : Int) b.num,
      Int.mul_assoc b.num (b.den : Int) (a.den : Int),
      Int.mul_comm (b.den : Int) (a.den : Int),
      ← Int.mul_assoc b.num (a.den : Int) (b.den : Int),
      Int.mul_comm b.num (a.den : Int)]

theorem hcDivPos_mul_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.divPos (RatQ.mul a b) b hb) a := by
  have hbnum : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  show ((a.num * b.num) * (b.den : Int)) * (a.den : Int) =
       a.num * (((a.den * b.den) * b.num.toNat : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hto]
  rw [Int.mul_assoc a.num b.num (b.den : Int),
      Int.mul_assoc a.num (b.num * (b.den : Int)) (a.den : Int),
      Int.mul_comm (b.num * (b.den : Int)) (a.den : Int),
      ← Int.mul_assoc (a.den : Int) b.num (b.den : Int),
      Int.mul_assoc (a.den : Int) b.num (b.den : Int),
      Int.mul_comm b.num (b.den : Int),
      ← Int.mul_assoc (a.den : Int) (b.den : Int) b.num]

theorem hcDivPos_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.divPos a b hb) := by
  have hanum : (0 : Int) < a.num := RatQ.pos_num_of_zero_lt ha
  show (0 : Int) * ((a.den * b.num.toNat : Nat) : Int) <
       (a.num * (b.den : Int)) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact RatQ.int_mul_pos hanum (RatQ.den_int_pos b)

/-! ### 2. `sumFinRatQ` & `FinSum` Cumulative Coupling Bridges -/

theorem hcSumFinRatQ_le_of_pointwise {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i : Fin n, RatQ.le (f i) (g i)) :
    RatQ.le (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    show RatQ.le
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
      (RatQ.add (sumFinRatQ (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (g ⟨n, Nat.lt_succ_self n⟩))
    exact RatQ.add_le_add
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem hcSumFinRatQ_scale_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul c (f i))) (RatQ.mul c (sumFinRatQ f)) := by
  induction n with
  | zero =>
    exact RatQ.eqv_symm (hcMul_zero_eqv c)
  | succ n ih =>
    show RatQ.eqv
      (RatQ.add (sumFinRatQ (fun i : Fin n => RatQ.mul c (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                (RatQ.mul c (f ⟨n, Nat.lt_succ_self n⟩)))
      (RatQ.mul c (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                            (f ⟨n, Nat.lt_succ_self n⟩)))
    have h1 := RatQ.add_eqv_congr
      (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.mul c (f ⟨n, Nat.lt_succ_self n⟩)))
    exact RatQ.eqv_trans h1 (RatQ.eqv_symm (RatQ.mul_add_eqv c _ _))

theorem hcSumFinRatQ_const (n : Nat) (c : RatQ) :
    RatQ.eqv (sumFinRatQ (fun _ : Fin n => c)) (RatQ.mul c (RatQ.ofNat n)) := by
  induction n with
  | zero =>
    exact RatQ.eqv_symm (hcMul_zero_eqv c)
  | succ n ih =>
    show RatQ.eqv (RatQ.add (sumFinRatQ (fun _ : Fin n => c)) c)
                  (RatQ.mul c (RatQ.ofNat (n + 1)))
    have h1 : RatQ.eqv (RatQ.add (sumFinRatQ (fun _ : Fin n => c)) c)
                       (RatQ.add (RatQ.mul c (RatQ.ofNat n)) (RatQ.mul c RatQ.one)) :=
      RatQ.add_eqv_congr ih (RatQ.eqv_symm (RatQ.mul_one_eqv c))
    have h2 : RatQ.eqv (RatQ.add (RatQ.mul c (RatQ.ofNat n)) (RatQ.mul c RatQ.one))
                       (RatQ.mul c (RatQ.add (RatQ.ofNat n) RatQ.one)) :=
      RatQ.eqv_symm (RatQ.mul_add_eqv c (RatQ.ofNat n) RatQ.one)
    have h3 : RatQ.eqv (RatQ.mul c (RatQ.add (RatQ.ofNat n) RatQ.one))
                       (RatQ.mul c (RatQ.ofNat (n + 1))) :=
      RatQ.mul_eqv_congr (RatQ.eqv_refl c) (RatQ.eqv_symm (hcOfNat_succ_eqv n))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

theorem hcSumFinRatQ_ofInt_eqv_finSum {n : Nat} (f : Fin n → Int) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.ofInt (f i))) (RatQ.ofInt (FinSum.finSum n f)) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    show RatQ.eqv
      (RatQ.add (sumFinRatQ (fun i : Fin n => RatQ.ofInt (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                (RatQ.ofInt (f ⟨n, Nat.lt_succ_self n⟩)))
      (RatQ.ofInt (FinSum.finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                   f ⟨n, Nat.lt_succ_self n⟩))
    have h1 := RatQ.add_eqv_congr
      (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.ofInt (f ⟨n, Nat.lt_succ_self n⟩)))
    have h2 : RatQ.eqv
        (RatQ.add (RatQ.ofInt (FinSum.finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                  (RatQ.ofInt (f ⟨n, Nat.lt_succ_self n⟩)))
        (RatQ.ofInt (FinSum.finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                     f ⟨n, Nat.lt_succ_self n⟩)) := by
      show ((FinSum.finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) * ((1 : Nat) : Int) +
            f ⟨n, Nat.lt_succ_self n⟩ * ((1 : Nat) : Int)) * ((1 : Nat) : Int) =
           (FinSum.finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
            f ⟨n, Nat.lt_succ_self n⟩) * ((1 * 1 : Nat) : Int)
      rw [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
    exact RatQ.eqv_trans h1 h2

/-! ### 3. Exact Integer & Rational 2-Term and 3-Term AM-GM Polynomial Identities -/

theorem hcInt_two_term_amgm_id (u v : Int) :
    (u - v) * (u - v) + 4 * u * v = (u + v) * (u + v) := by
  have hexp := RatQ.int_sub_sq_expand u v
  rw [hexp]
  have h4 : (4 : Int) * u * v = 2 * u * v + 2 * u * v := by
    have h22 : (4 : Int) = 2 + 2 := rfl
    rw [h22, Int.add_mul, Int.add_mul]
  have hrhs : (u + v) * (u + v) = u * u + v * v + 2 * u * v := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
    have h2 : (2 : Int) * u * v = u * v + u * v := by
      have h11 : (2 : Int) = 1 + 1 := rfl
      rw [h11, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [h2]
    rw [Int.add_assoc (u * u) (u * v) (u * v + v * v)]
    rw [Int.add_comm (u * v) (v * v)]
    rw [Int.add_left_comm (u * v) (v * v) (u * v)]
    rw [← Int.add_assoc (u * u) (v * v) (u * v + u * v)]
  rw [hrhs, h4, ← Int.add_assoc, Int.sub_add_cancel]

theorem hcInt_two_term_amgm (u v : Int) :
    4 * u * v ≤ (u + v) * (u + v) := by
  have hsq : (0 : Int) ≤ (u - v) * (u - v) := RatQ.int_sq_nonneg (u - v)
  have hadd := Int.add_le_add_right hsq (4 * u * v)
  rw [Int.zero_add, hcInt_two_term_amgm_id] at hadd
  exact hadd

private theorem int_mul_coeff_add (c1 c2 x : Int) : c1 * x + c2 * x = (c1 + c2) * x :=
  (Int.add_mul c1 c2 x).symm

/-- Exact positive-sum polynomial identity underlying 3-term rational AM-GM:
    `27 a^2 b + (a - b)^2 (8a + b) = (2a + b)^3`. -/
theorem hcInt_three_term_amgm_id (a b : Int) :
    27 * (a * a) * b + (a - b) * (a - b) * (8 * a + b) =
    (2 * a + b) * (2 * a + b) * (2 * a + b) := by
  let a3 : Int := a * a * a
  let a2b : Int := a * a * b
  let ab2 : Int := a * b * b
  let b3 : Int := b * b * b
  have h2a_sq : (2 * a + b) * (2 * a + b) = 4 * (a * a) + 4 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ht1 : (2 * a) * (2 * a) = 4 * (a * a) := by
      rw [RatQ.int_mul4 2 a 2 a]; rfl
    have ht2 : (2 * a) * b = 2 * (a * b) := Int.mul_assoc 2 a b
    have ht3 : b * (2 * a) = 2 * (a * b) := by
      rw [Int.mul_comm b (2 * a), Int.mul_assoc 2 a b]
    rw [ht1, ht2, ht3, Int.add_assoc (4 * (a * a)), ← Int.add_assoc (2 * (a * b)) (2 * (a * b)),
        int_mul_coeff_add 2 2 (a * b), ← Int.add_assoc]
    rfl
  have hrhs_exp : (2 * a + b) * (2 * a + b) * (2 * a + b) =
      8 * a3 + 12 * a2b + 6 * ab2 + b3 := by
    rw [h2a_sq, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : (4 * (a * a)) * (2 * a) = 8 * a3 := by
      rw [RatQ.int_mul4 4 (a * a) 2 a]; rfl
    have t2 : (4 * (a * a)) * b = 4 * a2b := Int.mul_assoc 4 (a * a) b
    have t3 : (4 * (a * b)) * (2 * a) = 8 * a2b := by
      have hsub : (a * b) * a = a * a * b := by
        rw [Int.mul_comm (a * b) a, ← Int.mul_assoc]
      rw [RatQ.int_mul4 4 (a * b) 2 a, hsub]; rfl
    have t4 : (4 * (a * b)) * b = 4 * ab2 := by
      rw [Int.mul_assoc 4 (a * b) b]
    have t5 : (b * b) * (2 * a) = 2 * ab2 := by
      rw [Int.mul_comm (b * b) (2 * a), Int.mul_assoc 2 a (b * b), ← Int.mul_assoc a b b]
    rw [t1, t2, t3, t4, t5]
    rw [Int.add_assoc (8 * a3) (4 * a2b) (8 * a2b + 4 * ab2),
        ← Int.add_assoc (4 * a2b) (8 * a2b) (4 * ab2),
        int_mul_coeff_add 4 8 a2b]
    have hc12 : (4 + 8 : Int) = 12 := rfl
    rw [hc12, ← Int.add_assoc (8 * a3) (12 * a2b) (4 * ab2),
        Int.add_assoc (8 * a3 + 12 * a2b) (4 * ab2) (2 * ab2 + b3),
        ← Int.add_assoc (4 * ab2) (2 * ab2) b3,
        int_mul_coeff_add 4 2 ab2]
    have hc6 : (4 + 2 : Int) = 6 := rfl
    rw [hc6, ← Int.add_assoc]
  have hpos_part : (a * a + b * b) * (8 * a + b) =
      8 * a3 + 1 * a2b + 8 * ab2 + b3 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have p1 : (a * a) * (8 * a) = 8 * a3 := by
      rw [Int.mul_comm (a * a) (8 * a), Int.mul_assoc 8 a (a * a), ← Int.mul_assoc a a a]
    have p2 : (a * a) * b = 1 * a2b := (Int.one_mul a2b).symm
    have p3 : (b * b) * (8 * a) = 8 * ab2 := by
      rw [Int.mul_comm (b * b) (8 * a), Int.mul_assoc 8 a (b * b), ← Int.mul_assoc a b b]
    rw [p1, p2, p3, ← Int.add_assoc]
  have hneg_part : (2 * a * b) * (8 * a + b) = 16 * a2b + 2 * ab2 := by
    rw [Int.mul_add]
    have n1 : (2 * a * b) * (8 * a) = 16 * a2b := by
      rw [Int.mul_assoc 2 a b, RatQ.int_mul4 2 (a * b) 8 a]
      have hsub : (a * b) * a = a * a * b := by
        rw [Int.mul_comm (a * b) a, ← Int.mul_assoc]
      rw [hsub]; rfl
    have n2 : (2 * a * b) * b = 2 * ab2 := by
      rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b) b]
    rw [n1, n2]
  have hno_sub :
      27 * a2b + (a * a + b * b) * (8 * a + b) =
      (2 * a + b) * (2 * a + b) * (2 * a + b) + (2 * a * b) * (8 * a + b) := by
    rw [hrhs_exp, hpos_part, hneg_part]
    have hl : 27 * a2b + (8 * a3 + 1 * a2b + 8 * ab2 + b3) =
        8 * a3 + 28 * a2b + 8 * ab2 + b3 := by
      rw [Int.add_comm (27 * a2b),
          Int.add_assoc (8 * a3 + 1 * a2b + 8 * ab2) b3 (27 * a2b),
          Int.add_comm b3 (27 * a2b),
          ← Int.add_assoc (8 * a3 + 1 * a2b + 8 * ab2) (27 * a2b) b3,
          Int.add_assoc (8 * a3 + 1 * a2b) (8 * ab2) (27 * a2b),
          Int.add_comm (8 * ab2) (27 * a2b),
          ← Int.add_assoc (8 * a3 + 1 * a2b) (27 * a2b) (8 * ab2),
          Int.add_assoc (8 * a3) (1 * a2b) (27 * a2b),
          int_mul_coeff_add 1 27 a2b]
      rfl
    have hr : (8 * a3 + 12 * a2b + 6 * ab2 + b3) + (16 * a2b + 2 * ab2) =
        8 * a3 + 28 * a2b + 8 * ab2 + b3 := by
      rw [Int.add_assoc (8 * a3 + 12 * a2b + 6 * ab2) b3 (16 * a2b + 2 * ab2),
          Int.add_comm b3 (16 * a2b + 2 * ab2),
          ← Int.add_assoc (8 * a3 + 12 * a2b + 6 * ab2) (16 * a2b + 2 * ab2) b3,
          ← Int.add_assoc (8 * a3 + 12 * a2b + 6 * ab2) (16 * a2b) (2 * ab2),
          Int.add_assoc (8 * a3 + 12 * a2b) (6 * ab2) (16 * a2b),
          Int.add_comm (6 * ab2) (16 * a2b),
          ← Int.add_assoc (8 * a3 + 12 * a2b) (16 * a2b) (6 * ab2),
          Int.add_assoc (8 * a3) (12 * a2b) (16 * a2b),
          int_mul_coeff_add 12 16 a2b,
          Int.add_assoc (8 * a3 + (12 + 16) * a2b) (6 * ab2) (2 * ab2),
          int_mul_coeff_add 6 2 ab2]
      rfl
    rw [hl, hr]
  have hterm_sub :
      (a - b) * (a - b) * (8 * a + b) =
      (a * a + b * b) * (8 * a + b) - (2 * a * b) * (8 * a + b) := by
    rw [RatQ.int_sub_sq_expand a b, Int.sub_mul]
  have h27 : 27 * (a * a) * b = 27 * a2b := Int.mul_assoc 27 (a * a) b
  rw [h27, hterm_sub]
  have hcancel :
      27 * a2b + ((a * a + b * b) * (8 * a + b) - (2 * a * b) * (8 * a + b)) +
        (2 * a * b) * (8 * a + b) =
      (2 * a + b) * (2 * a + b) * (2 * a + b) + (2 * a * b) * (8 * a + b) := by
    rw [Int.add_assoc, Int.sub_add_cancel]
    exact hno_sub
  have hfinal := congrArg (fun x => x - (2 * a * b) * (8 * a + b)) hcancel
  rw [Int.add_sub_cancel, Int.add_sub_cancel] at hfinal
  exact hfinal

theorem hcInt_three_term_amgm {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) :
    27 * (a * a) * b ≤ (2 * a + b) * (2 * a + b) * (2 * a + b) := by
  have h8a : (0 : Int) ≤ 8 * a := RatQ.int_mul_nonneg (by decide : (0 : Int) ≤ 8) ha
  have h8ab : (0 : Int) ≤ 8 * a + b := by
    have h := RatQ.int_add_le_add h8a hb
    rw [Int.add_zero] at h
    exact h
  have hterm : (0 : Int) ≤ (a - b) * (a - b) * (8 * a + b) :=
    RatQ.int_mul_nonneg (RatQ.int_sq_nonneg (a - b)) h8ab
  have hle := Int.add_le_add_left hterm (27 * (a * a) * b)
  rw [Int.add_zero, hcInt_three_term_amgm_id] at hle
  exact hle

/-- Exact rational 2-term AM-GM: `4 * u * v <= (u + v)^2`. -/
theorem hcRat_two_term_amgm (u v : RatQ) :
    RatQ.le (RatQ.mul (RatQ.ofInt 4) (RatQ.mul u v)) (RatQ.sq (RatQ.add u v)) := by
  let U : Int := u.num * (v.den : Int)
  let V : Int := v.num * (u.den : Int)
  let D : Int := (u.den : Int) * (v.den : Int)
  have hInt : 4 * U * V ≤ (U + V) * (U + V) := hcInt_two_term_amgm U V
  have hDnn : (0 : Int) ≤ D := RatQ.int_mul_nonneg (RatQ.den_int_nonneg u) (RatQ.den_int_nonneg v)
  have hscaled := RatQ.int_mul_le_mul_of_nonneg_right hInt hDnn
  show (4 * (u.num * v.num)) * (((u.den * v.den) * (u.den * v.den) : Nat) : Int) ≤
       ((u.num * (v.den : Int) + v.num * (u.den : Int)) *
        (u.num * (v.den : Int) + v.num * (u.den : Int))) * ((1 * (u.den * v.den) : Nat) : Int)
  rw [Nat.one_mul, Int.natCast_mul, Int.natCast_mul]
  have hlhs : (4 * (u.num * v.num)) * (D * D) = 4 * U * V * D := by
    have hUV : U * V = (u.num * v.num) * D := by
      show (u.num * (v.den : Int)) * (v.num * (u.den : Int)) =
           (u.num * v.num) * ((u.den : Int) * (v.den : Int))
      rw [RatQ.int_mul4 u.num (v.den : Int) v.num (u.den : Int), Int.mul_comm (v.den : Int) (u.den : Int)]
    rw [← Int.mul_assoc (4 * (u.num * v.num)) D D,
        Int.mul_assoc 4 (u.num * v.num) D, ← hUV, ← Int.mul_assoc 4 U V]
  exact by
    rw [hlhs]
    exact hscaled

/-- Exact rational 3-term AM-GM for `0 <= a`, `0 <= b`: `27 * a^2 * b <= (2 * a + b)^3`. -/
theorem hcRat_three_term_amgm {a b : RatQ} (ha : RatQ.le RatQ.zero a) (hb : RatQ.le RatQ.zero b) :
    RatQ.le (RatQ.mul (RatQ.ofInt 27) (RatQ.mul (RatQ.sq a) b))
            (hcCube (RatQ.add (RatQ.mul (RatQ.ofInt 2) a) b)) := by
  have han : (0 : Int) ≤ a.num := (RatQ.zero_le_iff a).mp ha
  have hbn : (0 : Int) ≤ b.num := (RatQ.zero_le_iff b).mp hb
  let A : Int := a.num * (b.den : Int)
  let B : Int := b.num * (a.den : Int)
  let D : Int := (a.den : Int) * (b.den : Int)
  have hAnn : (0 : Int) ≤ A := RatQ.int_mul_nonneg han (RatQ.den_int_nonneg b)
  have hBnn : (0 : Int) ≤ B := RatQ.int_mul_nonneg hbn (RatQ.den_int_nonneg a)
  have hInt : 27 * (A * A) * B ≤ (2 * A + B) * (2 * A + B) * (2 * A + B) :=
    hcInt_three_term_amgm hAnn hBnn
  -- Common factor scaling by positive `a.den^2 * b.den * (b.den^2 * 1)`
  have hLHS_num :
      (27 * (a.num * a.num * b.num)) *
        (((((1 * a.den) * b.den) * ((1 * a.den) * b.den)) * ((1 * a.den) * b.den) : Nat) : Int) =
      (27 * (A * A) * B) * ((a.den : Int) * (a.den : Int) * (b.den : Int)) := by
    rw [Nat.one_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    have hD3 : (D * D) * D =
        ((b.den : Int) * (b.den : Int) * (a.den : Int)) *
        ((a.den : Int) * (a.den : Int) * (b.den : Int)) := by
      show (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (b.den : Int))) *
             ((a.den : Int) * (b.den : Int)) = _
      rw [RatQ.int_mul4 (a.den : Int) (b.den : Int) (a.den : Int) (b.den : Int)]
      rw [Int.mul_assoc ((a.den : Int) * (a.den : Int)) ((b.den : Int) * (b.den : Int)) ((a.den : Int) * (b.den : Int))]
      rw [Int.mul_comm ((a.den : Int) * (a.den : Int))]
      rw [Int.mul_assoc ((b.den : Int) * (b.den : Int)) ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (a.den : Int))]
      rw [Int.mul_assoc (a.den : Int) (b.den : Int) ((a.den : Int) * (a.den : Int)),
          Int.mul_comm (b.den : Int) ((a.den : Int) * (a.den : Int)),
          ← Int.mul_assoc ((b.den : Int) * (b.den : Int)) (a.den : Int) (((a.den : Int) * (a.den : Int)) * (b.den : Int))]
    have hAAB : (a.num * a.num * b.num) * ((b.den : Int) * (b.den : Int) * (a.den : Int)) =
        (A * A) * B := by
      rw [RatQ.int_mul4 (a.num * a.num) b.num ((b.den : Int) * (b.den : Int)) (a.den : Int)]
      rw [RatQ.int_mul4 a.num a.num (b.den : Int) (b.den : Int)]
    show (27 * (a.num * a.num * b.num)) * ((D * D) * D) =
         (27 * (A * A) * B) * ((a.den : Int) * (a.den : Int) * (b.den : Int))
    rw [hD3, ← Int.mul_assoc (27 * (a.num * a.num * b.num)),
        Int.mul_assoc 27 (a.num * a.num * b.num), hAAB, ← Int.mul_assoc 27 (A * A) B]
  have hRHS_num :
      (((2 * a.num * (b.den : Int) + b.num * ((1 * a.den : Nat) : Int)) *
        (2 * a.num * (b.den : Int) + b.num * ((1 * a.den : Nat) : Int))) *
       (2 * a.num * (b.den : Int) + b.num * ((1 * a.den : Nat) : Int))) *
        ((1 * (a.den * a.den * b.den) : Nat) : Int) =
      ((2 * A + B) * (2 * A + B) * (2 * A + B)) * ((a.den : Int) * (a.den : Int) * (b.den : Int)) := by
    rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul, Int.natCast_mul]
    have h2A : 2 * a.num * (b.den : Int) = 2 * A := Int.mul_assoc 2 a.num (b.den : Int)
    rw [h2A]
  have hfac_nn : (0 : Int) ≤ (a.den : Int) * (a.den : Int) * (b.den : Int) :=
    RatQ.int_mul_nonneg
      (RatQ.int_mul_nonneg (RatQ.den_int_nonneg a) (RatQ.den_int_nonneg a))
      (RatQ.den_int_nonneg b)
  show (27 * (a.num * a.num * b.num)) *
         (((((1 * a.den) * b.den) * ((1 * a.den) * b.den)) * ((1 * a.den) * b.den) : Nat) : Int) ≤
       (((2 * a.num * (b.den : Int) + b.num * ((1 * a.den : Nat) : Int)) *
         (2 * a.num * (b.den : Int) + b.num * ((1 * a.den : Nat) : Int))) *
        (2 * a.num * (b.den : Int) + b.num * ((1 * a.den : Nat) : Int))) *
         ((1 * (a.den * a.den * b.den) : Nat) : Int)
  rw [hLHS_num, hRHS_num]
  exact RatQ.int_mul_le_mul_of_nonneg_right hInt hfac_nn

end HardConformalCert.Core
