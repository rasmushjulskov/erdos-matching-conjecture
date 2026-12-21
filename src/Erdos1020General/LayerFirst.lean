import Erdos1020General.TraceClose

/-! A one-square proof of the degree-one bound for the selector.
The two inputs u and v have been rescaled so that disjoint averaging
uses their common weighted mean. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ} {a b c u v w : ℝ}

def blend (b x y : ℝ) := (1-b)*x+b*y

def damp (m : ℕ) : ℝ := if m = 2 then 5/16 else 1/2

def allowance (m : ℕ) : ℝ := if m = 2 then 13/16 else if m = 3 then 1 else 3/4

theorem damp_pos (m : ℕ) : 0 < damp m := by
  unfold damp
  split <;> norm_num

theorem damp_eq (hm : 3 ≤ m) : damp m = 1/2 := ite_eq_right (by omega)

theorem allowance_eq (hm : 3 ≤ m) : allowance m = if m = 3 then 1 else 3/4 :=
  ite_eq_right (by omega)

structure Size (m t n : ℕ) : Prop where
  hm : 2 ≤ m
  ht : 2 ≤ t
  pop : n = (m+1)*t

theorem blend_mono {x y z p : ℝ} (hb : 0 ≤ b) (bb : b ≤ 1) (h : x ≤ z) (g : y ≤ p) :
    blend b x y ≤ blend b z p :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr bb))
    (mul_le_mul_of_nonneg_left g hb)

theorem blend_nn {x y : ℝ} (hb : 0 ≤ b) (bb : b ≤ 1) (h : 0 ≤ x) (g : 0 ≤ y) :
    0 ≤ blend b x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr bb) h) (mul_nonneg hb g)

theorem weighted_sq (a0 : 0 ≤ a) (a1 : a ≤ 2/3) (b0 : 0 ≤ b)
    (ab : a+b=1) (u v : ℝ) :
    a*(a*u+b*v)^2 ≤ 7/12*a*u^2+b*v^2 := by
  have cap : a*(12/7*a+b) ≤ 62/63 := by
    linarith only [mul_nonneg (sub_nonneg.mpr a1)
      (by positivity : 0 ≤ 5/7*a+31/21),congrArg (· * a) ab]
  have z : 0 ≤ 7/12*a*u^2+b*v^2 := by positivity
  have e : (a*u+b*v)^2 ≤ (12/7*a+b)*(7/12*a*u^2+b*v^2) := by
    linarith only [mul_nonneg (mul_nonneg a0 b0) (sq_nonneg (7*u-12*v))]
  linarith only [mul_le_mul_of_nonneg_left e a0,mul_le_mul_of_nonneg_right cap z,z]

theorem first_costs (hm : 3 ≤ m) (w0 : 0 ≤ w) (cap : w ≤ if m = 3 then 4/5 else 5/7) :
    1/(4*(1+w))+7/12*w ≤ allowance m ^ 2 ∧
    1/4+w ≤ allowance m ^ 2*(1+w) := by
  have pos : 0 < 4*(1+w) := by positivity
  rw [allowance_eq hm]
  split_ifs at cap ⊢
  · constructor
    · rw [← le_sub_iff_add_le,div_le_iff₀ pos]
      linarith only [w0,mul_le_mul_of_nonneg_right cap w0,cap]
    linarith
  constructor
  · rw [← le_sub_iff_add_le,div_le_iff₀ pos]
    linarith only [mul_nonneg (sub_nonneg.mpr cap) (by positivity : 0 ≤ 28*w+21)]
  linarith

theorem first_identity (w0 : 0 ≤ w) (b u v : ℝ) :
    blend b ((1+w)*(blend b u v - u/(2*(1+w)))^2) ((blend b u v - v/2)^2) =
      (1-b)*u^2/(4*(1+w))+b*v^2/4+(1-b)*w*(blend b u v)^2 := by
  unfold blend
  field_simp
  ring

theorem first (hm : 3 ≤ m) (hb : 1/3 ≤ b) (bb : b ≤ 1) (w0 : 0 ≤ w)
    (cap : w ≤ if m = 3 then 4/5 else 5/7) (hc : 1+w ≤ c) (u v : ℝ) :
    blend b ((1+w)*(blend b u v - u/(2*(1+w)))^2) ((blend b u v - v/2)^2) ≤
      allowance m^2 * blend b (u^2) (c*v^2) := by
  have b0 : 0 ≤ b := by linarith
  have a0 := sub_nonneg.mpr bb
  have h := weighted_sq a0 (by linarith : 1-b ≤ 2/3) b0 (by ring) u v
  obtain ⟨x,y⟩ := first_costs hm w0 cap
  have z := y.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  rw [first_identity w0]
  unfold blend
  rw [div_eq_mul_inv _ (4*(1+w))] at x ⊢
  linarith only [mul_le_mul_of_nonneg_left h w0,
    mul_le_mul_of_nonneg_right x (mul_nonneg a0 (sq_nonneg u)),
    mul_le_mul_of_nonneg_right z (mul_nonneg b0 (sq_nonneg v))]

#print axioms weighted_sq
#print axioms first
end Erdos1020.Slice.TwoLayer
