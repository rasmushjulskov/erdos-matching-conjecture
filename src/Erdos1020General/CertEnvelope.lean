import Erdos1020General.CertGram

/-! A polynomial evaluated on a box only needs a list of basis values
in [-1,1]. We separate the constant coefficient for the signed bound. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {T : Type*} [Fintype T]

structure Coeff (T : Type*) where
  center : ℝ
  tail : T → ℝ

namespace Coeff
def zero (T : Type*) : Coeff T := ⟨0,fun _ => 0⟩

def val (p : Coeff T) (x : T → ℝ) := p.center + ∑ t, p.tail t * x t
def rad (p : Coeff T) := ∑ t, |p.tail t|
def norm (p : Coeff T) := |p.center| + p.rad
def top (p : Coeff T) := p.center + p.rad
def mix (p q : Coeff T) (a : ℝ) :=
  Coeff.mk (p.center + a*q.center) (fun t => p.tail t + a*q.tail t)

variable (p q : Coeff T) {x : T → ℝ}

theorem mix_val (a : ℝ) (x : T → ℝ) :
    (p.mix q a).val x = p.val x + a*q.val x := by
  simp only [mix,val,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

@[simp] theorem zero_val (x : T → ℝ) : (zero T).val x = 0 := by simp [zero,val]

theorem rad_le (hx : ∀ t, |x t| ≤ 1) : |p.val x - p.center| ≤ p.rad := by
  rw [val,add_sub_cancel_left]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun t _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx t)

theorem val_upper (hx : ∀ t, |x t| ≤ 1) : p.val x ≤ p.top := by
  unfold top
  linarith only [(abs_le.mp (p.rad_le hx)).2]

theorem val_abs (hx : ∀ t, |x t| ≤ 1) : |p.val x| ≤ p.norm := by
  have e := abs_add_le p.center (p.val x - p.center)
  rw [add_sub_cancel] at e
  exact e.trans (add_le_add_right (p.rad_le hx) _)

theorem norm_nonneg : 0 ≤ p.norm := add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem scaled_val (hx : ∀ t, |x t| ≤ 1) {z b : ℝ} (hz : |z| ≤ b) :
    p.val x * z ≤ b * p.norm := by
  apply le_trans (le_abs_self _)
  rw [abs_mul,mul_comm b]
  exact mul_le_mul (p.val_abs hx) hz (abs_nonneg _) p.norm_nonneg

theorem divisor (hx : ∀ t, |x t| ≤ 1) {a e : ℝ} (he : |a - p.val x| ≤ e) :
    2 * |p.center| - p.norm - e ≤ |a| := by
  have h := abs_add_le (p.val x - p.center) (a - p.val x)
  rw [sub_add_sub_cancel'] at h
  have h' := abs_add_le (p.center - a) a
  rw [sub_add_cancel,abs_sub_comm p.center a] at h'
  unfold norm
  linarith only [h,h',he,p.rad_le hx]

end Coeff

theorem residual_inverse {a v L e : ℝ} (pos : 0 < L)
    (lo : L ≤ |a|) (h : |1-a*v| ≤ e) : |a⁻¹-v| ≤ e/L := by
  have ne := abs_pos.mp (lt_of_lt_of_le pos lo)
  apply (le_div_iff₀ pos).mpr
  apply le_trans (mul_le_mul_of_nonneg_left lo (abs_nonneg _))
  rwa [← abs_mul, sub_mul, inv_mul_cancel₀ ne, mul_comm v]

theorem product_error {a b p q e f P Q : ℝ} (ha : |a-p| ≤ e) (hb : |b-q| ≤ f)
    (hp : |p| ≤ P) (hq : |q| ≤ Q) :
    |a*b-p*q| ≤ e*(Q+f)+P*f := by
  have hb' : |b| ≤ Q+f := by
    have h := abs_add_le q (b-q)
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add hq hb)
  rw [show a*b-p*q = (a-p)*b + p*(b-q) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul ha hb' (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [abs_mul]
  exact mul_le_mul hp hb (abs_nonneg _) ((abs_nonneg _).trans hp)

#print axioms Coeff.divisor
#print axioms residual_inverse
#print axioms product_error
end Erdos1020.Slice.Certificate
