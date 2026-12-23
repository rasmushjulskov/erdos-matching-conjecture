import Erdos1020General.SectionBlend

/-! Endpoint comparisons for affine quantities, variance thresholds
and cubic allowances. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered.Sections
variable {l e h q k w : ℝ} {a b : ℝ → ℝ}

theorem between_points (lo : l ≤ e) (hi : e ≤ h) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ e = (1-t)*l+t*h := by
  rcases (lo.trans hi).eq_or_lt with r|r
  · have eq := le_antisymm (hi.trans_eq r.symm) lo
    exact ⟨0,le_rfl,zero_le_one,by simp [eq]⟩
  have p := sub_pos.mpr r
  exact ⟨(e-l)/(h-l),div_nonneg (sub_nonneg.mpr lo) p.le,
    (div_le_one p).mpr (by linarith),by field_simp; ring⟩

theorem affine_le (f : Flat a) (g : Flat b) (lo : l ≤ e) (hi : e ≤ h)
    (u : a l ≤ b l) (v : a h ≤ b h) : a e ≤ b e := by
  obtain ⟨t,t0,t1,eq⟩ := between_points lo hi
  rw [eq,f,g]
  exact add_le_add (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr t1))
    (mul_le_mul_of_nonneg_left v t0)

theorem weighted_min (f : Flat a) (lo : l ≤ e) (hi : e ≤ h)
    (inc : a l ≤ a h) (u : w ≤ (1-l)*a l) (v : w ≤ (1-h)*a h) :
    w ≤ (1-e)*a e := by
  obtain ⟨t,t0,t1,eq⟩ := between_points lo hi
  rw [eq,f]
  have z := mul_nonneg (mul_nonneg t0 (sub_nonneg.mpr t1))
    (mul_nonneg (sub_nonneg.mpr (lo.trans hi)) (sub_nonneg.mpr inc))
  linarith only [z,mul_le_mul_of_nonneg_left u (sub_nonneg.mpr t1),mul_le_mul_of_nonneg_left v t0]

theorem cubic_min (lo : l ≤ e) (hi : e ≤ h) (l0 : 0 ≤ l) (h1 : h ≤ 1)
    (k0 : 0 ≤ k) (v : w ≤ (1+k*l)^2*(1-l)) (y : w ≤ (1+k*h)^2*(1-h)) :
    w ≤ (1+k*e)^2*(1-e) := by
  have g : 0 ≤ e := l0.trans lo
  have a : 0 ≤ 1+k*l := by positivity
  have b : 0 ≤ 1+k*e := by positivity
  have m : 0 ≤ k*(1-h) := mul_nonneg k0 (sub_nonneg.mpr h1)
  rcases le_total (1+k*e) (2*k*(1-e)) with u|u
  · refine v.trans ?_
    have f := mul_le_mul_of_nonneg_left lo k0
    have d := sub_nonneg.mpr lo
    have z := mul_le_mul_of_nonneg_left (show 1+k*l ≤ 2*k*(1-e) by linarith only [u,f]) (mul_nonneg d a)
    have t := mul_nonneg (mul_nonneg (sq_nonneg (e-l)) (sq_nonneg k))
      (sub_nonneg.mpr (hi.trans h1))
    linarith only [z,t]
  refine y.trans ?_
  have t := mul_le_mul_of_nonneg_left hi k0
  have z := mul_le_mul_of_nonneg_left u (mul_nonneg (sub_nonneg.mpr hi) b)
  have f := mul_nonneg (mul_nonneg k0 (sq_nonneg (h-e)))
    (show 0 ≤ 2*(1+k*e)-k*(1-h) by linarith only [u,t,b])
  linarith only [z,f]

theorem vertex {a b t d H K y : ℝ} (hd : 0 < d) (hb : 0 < b) (hy : 0 ≤ y)
    (u : b*t-d*a ≤ K) (w : 4*b*d*a*t+K^2 ≤ 4*b*d*H^2) :
    (a+b*y)*(t-d*y) ≤ H^2 := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*b*d)).mp
  linarith only [w,sq_nonneg (2*b*d*y-K),mul_le_mul_of_nonneg_right u
    (by positivity : 0 ≤ 4*b*d*y)]

#print axioms affine_le
#print axioms weighted_min
#print axioms cubic_min
#print axioms vertex
end Erdos1020.Slice.LinkPrice
