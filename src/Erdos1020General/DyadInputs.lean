import Erdos1020General.DyadRoster

/-! Correctness of the common parameter formulas and all fixed-pair inputs. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice Slice.Parameters

namespace Make

variable {g : Grid} {t : Site g} {a b c D E : Ball} {z : ℝ} {m r : ℕ}

def Represents (t : Site g) (f : Three) (u : ℝ × ℝ × ℝ) :=
  Contains t f.1 u.1 ∧ Contains t f.2.1 u.2.1 ∧ Contains t f.2.2 u.2.2

theorem ok_zero (t : Site g) : Contains t zero 0 := by
  simpa [zero] using Contains.literal t 0

theorem ok_one (t : Site g) : Contains t one 1 := by
  simpa [one] using Contains.literal t 1

theorem ok_reci (t : Site g) (n : ℕ) : Contains t (reci n) (reciprocal n) := by
  simpa [reciprocal,reci] using Contains.fraction t 1 n

theorem divide (h : Contains t a x) (n : ℕ) :
    Contains t (mul g a (reci n)) (x/n) := by
  rw [div_eq_mul_one_div]
  exact h.product (ok_reci t n)

theorem multiple (h : Contains t a x) (n : ℕ) :
    Contains t (a.times n) ((n:ℝ)*x) := by
  simpa only [Int.cast_natCast,mul_comm] using h.times (n:ℤ)

theorem square (h : Contains t a x) : Contains t (mul g a a) (x^2) := by
  rw [sq]; exact h.product h

theorem ok_choose (n k : ℕ) : choose n k = n.choose k := by
  induction k generalizing n with
  | zero => simp [choose]
  | succ k ih =>
    cases n with
    | zero => simp [choose]
    | succ n =>
      rw [choose,ih,Nat.add_one_mul_choose_eq,Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem ok_smaller (t : Site g) (n a b : ℕ) :
    Contains t (smaller n a b) (smallerChoice n a b) := by
  rw [smaller,ok_choose,ok_choose,smallerChoice]
  simpa only [Int.cast_natCast] using
    Contains.fraction t ((n-max a b).choose (min a b)) (n.choose (min a b))

theorem ok_den (h : Contains t a x) (f : Contains t b y) :
    Contains t (den g a b) (Parameters.den x y) :=
  (ok_one t).sub ((f.product h).div ((ok_one t).sub h))

theorem ok_weight (h : Contains t a x) (f : Contains t b y) :
    Contains t (weight g a b) (Parameters.weight x y) :=
  f.div (ok_den h f)

theorem ok_point (t : Site g) (k r : ℕ) :
    Contains t (point g k r) (Parameters.point k r) :=
  ok_weight (ok_reci t r) (ok_smaller t _ _ _)

theorem ok_pack (h : Contains t a x) (f : Contains t b y)
    (u1 : Contains t c u) (v1 : Contains t D v) (q : Contains t E z) :
    Represents t (pack g a b c D E) (Parameters.pack x y u v z) :=
  ⟨ok_weight f u1,ok_weight f v1,
    ((((ok_one t).sub (h.product f)).product h).product q).div
      ((ok_den f u1).product (ok_den f v1))⟩

theorem ok_join {hi lo : Three} {s l : ℝ × ℝ × ℝ}
    (h : Contains t a x) (f : Contains t b y) (r : Represents t hi s) (w : Represents t lo l) :
    Covers t (join g a b hi lo) (Symbolic.target (Parameters.join x y s l)) := by
  rintro (_|_|_|_|_|_|i)
  · exact h
  · exact f
  · exact r.1
  · exact r.2.1
  · exact w.1
  · exact w.2.1
  exact r.2.2.div ((ok_one t).sub (h.product f))

theorem ok_fixed (t : Site g) (hm : 2 ≤ m) (hr : 3 ≤ r) :
    Covers t (fixed g m r) (Symbolic.target (exactInputs m r)) := by
  rw [← fixed_eq hm hr]
  let b := Parameters.point (m+1) r
  let B := Parameters.point m r
  exact ok_join (ok_reci t m) (ok_reci t r)
    (s := (b,B,(B-b)*((m:ℝ)-reciprocal r)))
    (l := (Parameters.point (m+1) (r-1),Parameters.point m (r-1),0))
    ⟨ok_point t _ _,ok_point t _ _,((ok_point t m r).sub (ok_point t (m+1) r)).product
      ((Contains.literal t m).sub (ok_reci t r))⟩
    ⟨ok_point t _ _,ok_point t _ _,ok_zero t⟩

theorem ok_prev (h : Contains t a x) : Contains t (prev g a) (x/(1-x)) :=
  h.div ((ok_one t).sub h)

end Make

#print axioms Make.ok_choose
#print axioms Make.ok_smaller
#print axioms Make.ok_point
#print axioms Make.ok_pack
#print axioms Make.ok_join
#print axioms Make.ok_fixed
end Erdos1020.Dyad
