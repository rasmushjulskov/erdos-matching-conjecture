import Erdos1020General.RankLast

/-! A quadratic majorant for the shortfall. Two upper bounds on the same error replace a sum of square-root and linear charges. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

theorem hinge {w y z m₀ t : ℝ} (p : 0 ≤ w) (h : w ≤ 1) (k : 0 < w → y ≤ z) :
    w*max 0 (t-z) ≤ w*max 0 (t-m₀)+max 0 (m₀-y-max 0 (m₀-t)) := by
  rcases p.eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul,zero_add]
    exact le_max_left _ _
  apply le_trans _ (add_le_add (le_refl _) (mul_le_of_le_one_left (le_max_left 0 _) h))
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ p
  apply max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
  have g : max 0 (t-m₀) - max 0 (m₀-t) = t-m₀ := by
    rcases le_total t m₀ with l|l
    · rw [max_eq_left (sub_nonpos.mpr l),max_eq_right (sub_nonneg.mpr l)]; ring
    rw [max_eq_right (sub_nonneg.mpr l),max_eq_left (sub_nonpos.mpr l),sub_zero]
  linarith only [g,k e,le_max_right 0 (m₀-y-max 0 (m₀-t))]

theorem parabola (x d u : ℝ) :
    4*(d+2*u)*max 0 (-x-d) ≤ x^2-4*u*x+4*u^2 := by
  rcases le_total (-x-d) 0 with l|l
  · rw [max_eq_left l,mul_zero]
    linarith only [sq_nonneg (x-2*u)]
  rw [max_eq_right l]
  linarith only [sq_nonneg (x+2*d+2*u)]

theorem shortfall_estimate {α : Type*} {D : Finset α} (ne : D.Nonempty)
    {F W J : α → ℝ} {M₀ t u s : ℝ} (eq : avg D F = M₀)
    (var : avg D (fun i => (F i-M₀)^2) ≤ s*M₀)
    (s0 : 0 ≤ s) (u0 : 0 < u) (su : s ≤ 4*u) (st : s*t ≤ 4*u^2)
    (w : ∀ i ∈ D, 0 ≤ W i ∧ W i ≤ 1) (v : ∀ i ∈ D, 0 < W i → F i ≤ J i) :
    (avg D fun i => W i*max 0 (t-J i)) ≤ avg D W*max 0 (t-M₀)+u := by
  let d := max 0 (M₀-t)
  have dn : 0 ≤ d := le_max_left _ _
  have g := avg_mono (fun i hi => hinge (m₀ := M₀) (t := t) (w i hi).1 (w i hi).2 (v i hi))
  rw [avg_add,avg_mul_right] at g
  apply g.trans
  apply add_le_add (le_refl _)
  have h := avg_mono (A := D) fun i _ => parabola (F i-M₀) d u
  rw [avg_mul_left,avg_add,avg_sub,avg_mul_left,avg_sub,eq,avg_const ne,
    sub_self,mul_zero,sub_zero,avg_const ne] at h
  simp only [neg_sub] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*(d+2*u))).mp
  have dt : M₀-t ≤ d := le_max_right _ _
  linarith only [h,var,st,mul_le_mul_of_nonneg_left dt s0,mul_le_mul_of_nonneg_right su dn]

#print axioms hinge
#print axioms parabola
#print axioms shortfall_estimate
end Erdos1020.Slice.Traces.Low
