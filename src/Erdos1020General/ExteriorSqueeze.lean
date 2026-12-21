import Erdos1020General.ExteriorBand

/-! Any pair with the exterior link and off-row estimates has uniformly
positive exterior mass. The population is the exterior population. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z : Row n → ℝ} {a c q t d u b : ℝ}

structure Model (r : ℕ) (W Z : Row n → ℝ) (a c : ℝ) : Prop extends Costs r W Z where
  room : 16*(r-1) ≤ n
  coeff : 0 ≤ c ∧ c ≤ 1
  pos : 0 < mean r W
  link : ∀ i, siteMean r W i ≤ 7/3*mean r W
  localTest : ∀ X ∈ space r (Fin n), 0 < W X → a+c*K r univ W X ≤ K r univ Z X
  credit : mean r Z ≤ (c+a*50/27)*mean r W
  scale : rate n r * ((1-1/(15*((r:ℝ)-1)))*(1-23/(50*(r:ℝ)))) ≤ a

theorem Model.test (h : Model r W Z a c) (hr : 3 ≤ r) (p : Price q t d u)
    (pq : 0 ≤ 1-50/27*q) (pb : 0 ≤ b) (hb : rate n r * b ≤ a)
    (cost : u+11/98 < b*(1-50/27*q)) : q < mean r W := by
  by_contra! small
  have bnd := rates hr h.room
  have v := h.linear_bound hr bnd.1 bnd.2.1 h.link p small
  have y := h.band hr h.room h.coeff.1 h.coeff.2 h.pos v h.localTest
  have pos := rate_pos (by omega : 2 ≤ r) (show r < n by have := bnd.1; omega)
  have ap := (mul_nonneg pos.le pb).trans hb
  linarith only [y,h.credit,mul_le_mul_of_nonneg_right hb pq,
    mul_lt_mul_of_pos_left cost pos,mul_le_mul_of_nonneg_left small ap]

theorem scale_lower {r₀ : ℕ} (hr : 3 ≤ r₀) (rr : r₀ ≤ r) :
    (1-1/(15*((r₀:ℝ)-1)))*(1-23/(50*(r₀:ℝ))) ≤
      (1-1/(15*((r:ℝ)-1)))*(1-23/(50*(r:ℝ))) := by
  have h : (3:ℝ) ≤ r₀ := by exact_mod_cast hr
  have j : (r₀:ℝ) ≤ r := by exact_mod_cast rr
  have g : 0 < 15*((r₀:ℝ)-1) := by linarith
  have e : 0 < 50*(r₀:ℝ) := by linarith
  have l := sub_le_sub_left (one_div_le_one_div_of_le g
    (by linarith : 15*((r₀:ℝ)-1) ≤ 15*((r:ℝ)-1))) 1
  have m := sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 23)
    e (by linarith : 50*(r₀:ℝ) ≤ 50*(r:ℝ))) 1
  exact mul_le_mul l m (sub_nonneg.mpr ((div_le_iff₀ e).mpr (by linarith)))
    ((sub_nonneg.mpr ((div_le_iff₀ g).mpr (by linarith))).trans l)

theorem Model.floor (h : Model r W Z a c) (hr : 3 ≤ r) : 1/25 < mean r W := by
  have lb := (mul_le_mul_of_nonneg_left (scale_lower (by decide : 3 ≤ 3) hr)
    (by unfold rate; positivity : 0 ≤ rate n r)).trans h.scale
  exact h.test hr first_price (by norm_num) (by norm_num) lb (by norm_num)

theorem Model.strong (h : Model r W Z a c) (hr : 5 ≤ r) : 1/20 < mean r W := by
  have lb := (mul_le_mul_of_nonneg_left (scale_lower (by decide : 3 ≤ 5) hr)
    (by unfold rate; positivity : 0 ≤ rate n r)).trans h.scale
  exact h.test (by omega) second_price (by norm_num) (by norm_num) lb (by norm_num)

#print axioms Model.floor
#print axioms Model.strong
end Erdos1020.Slice.Exterior
