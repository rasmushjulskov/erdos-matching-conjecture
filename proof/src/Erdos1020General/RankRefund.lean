import Erdos1020General.RankNoise

/-! A single square treats both signs of the higher spectral multipliers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem shifted_cross (hr : r ≤ n) {F J : Row n → ℝ} (hj : mean r J = 0)
    (a b : ℝ) :
    0 ≤ b^2 * ip r J J + a*b*ip r F J + a^2/4 * cov r F F := by
  let L := shift F (mean r F)
  have m : ip r L J = ip r F J := by
    have e : avg (space r (Fin n)) J = 0 := hj
    unfold ip dot L shift
    simp only [sub_mul,avg_sub,avg_mul_left,e,mul_zero,sub_zero]
  have z : ip r L L = cov r F F := by
    rw [← centered_square hr]
    simp only [ip,dot,L,shift,sq]
  rw [← z,← m]
  unfold ip dot
  rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
  refine div_nonneg (sum_nonneg fun X _ => ?_) (Nat.cast_nonneg _)
  linarith only [sq_nonneg (b*J X + a/2*L X)]

theorem square_cut {x c b D₀ j i V : ℝ} (x0 : 0 ≤ x) (x1 : x < 1)
    (c0 : 0 < c) (b0 : 0 < b)
    (h : b^2*V ≤ (c*x-c)*(b*i) + c*(c*x)*(b^2*D₀))
    (p : 0 ≤ b^2*V + c*(1-x)*b*j + (c*(1-x))^2/16) :
    i-j ≤ c*(1/(16*b)+x/(1-x)*b*D₀) := by
  have t := sub_pos.mpr x1
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos c0 t) b0)).mp
  have e : c*(1-x)*b*(c*(1/(16*b)+x/(1-x)*b*D₀)) =
      c^2*(1-x)/16+c^2*x*b^2*D₀ := by field_simp
  rw [e]
  linarith only [h,p,mul_nonneg (sq_nonneg c) (mul_nonneg x0 t.le)]

theorem refund_bound (f : Frame m r M T) (hm : 3 ≤ m) (G : Family n) (H : Row n → ℝ)
    {F : Row n → ℝ} (prob : Probability r F) :
    let b := lowWeight (m+1) r
    let c := lo r (n-r)
    let x := xParam m
    refund m r G H - ip r F (tail m r G H) ≤
      c * (1/(16*b)+x/(1-x)*b*higherLoss m r G H) := by
  have hn := f.room_all
  have hr := f.hr
  have c : 0 < lo r (n-r) := by
    unfold lo
    exact div_pos (by exact_mod_cast (by omega : 0 < r-1))
      (by exact_mod_cast (by omega : 0 < n-r-1))
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have p := shifted_cross (F := F) f.within.le (residual_mean f G H)
    (lo r (n-r)*(1-xParam m)) (lowWeight (m+1) r)
  apply square_cut (x_pos f.hm).le (lt_of_le_of_lt (x_half f.hm) (by norm_num))
    c b (spectral_row f hm G H)
  linarith only [p,mul_le_mul_of_nonneg_left prob.quarter
    (sq_nonneg (lo r (n-r)*(1-xParam m)))]

#print axioms square_cut
#print axioms refund_bound
end Erdos1020.Slice.Traces.Low
