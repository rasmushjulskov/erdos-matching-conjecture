import Erdos1020General.LinkPriceBounds

/-! The ratio correction is small but its lower bound contributes
positively in the cancellation at the left endpoint. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}

namespace Place
variable (p : Place m r z)
include p

theorem ratio_low :
    xParam m^2/(2*(1+z.X)) ≤ Slice.failure m r/Slice.failure (m+1) r-1 := by
  have v := p.hm2
  have w := p.hr
  refine le_trans ?_ (Weights.ratio_low v (by omega : 2 ≤ r))
  have g := p.pos
  refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity : 0 < 2*(1+xParam m)) (by linarith only [p.x])) ?_
  unfold xParam
  field_simp
  exact le_rfl

theorem ratio_high :
    Slice.failure m r/Slice.failure (m+1) r-1 ≤ xParam m^2/(2*(1-z.X)-z.X*z.X) := by
  have v := p.hm2
  have w := p.hr
  refine le_trans (Weights.ratio_high v (by omega : 2 ≤ r)) ?_
  have h : 0 < 2*(m:ℝ)*(m-1)-1 := by
    have k : (2:ℝ) ≤ m := by exact_mod_cast v
    nlinarith
  have b : 2*(1-z.X)-z.X*z.X ≤ 2*(1-xParam m)-xParam m^2 := by
    linarith only [p.x,pow_le_pow_left₀ p.pos.le p.x 2]
  have c := p.w0.trans_le b
  apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg _) p.w0 b)
  rw [xParam] at c ⊢
  field_simp
  linarith only

omit p in
theorem weight_change (hm : 2 ≤ m) (hr : 3 ≤ r) (n : ℕ) :
    excessB (actual n m r) =
    (1+lowWeight m r*(1/(r:ℝ))/Ordered.Sections.R r)*
      (Slice.failure m r/Slice.failure (m+1) r-1) := by
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have t := Weights.gap_identity hm (by omega : 2 ≤ r)
  have eq : lowWeight m r*(1/(r:ℝ))/Ordered.Sections.R r = lowWeight m r/((r:ℝ)-1) := by
    have a : (0:ℝ) < r := by positivity
    have d : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
    rw [R_eq hr,show 1-1/(r:ℝ) = ((r:ℝ)-1)/r by field_simp]
    field_simp
  change (lowWeight m r-lowWeight (m+1) r)/lowWeight (m+1) r = _
  rw [eq,div_eq_iff b.ne',t]
  ring

theorem epsilon0 (n : ℕ) : 0 ≤ excessB (actual n m r) :=
  div_nonneg (sub_nonneg.mpr p.lowB) p.bpos.le

theorem epsilon (n : ℕ) : excessB (actual n m r) ≤ xParam m^2*z.Z := by
  have h : 1+lowWeight m r*(1/(r:ℝ))/Ordered.Sections.R r ≤ 1+z.B*z.y/z.R :=
    add_le_add_right (div_le_div₀ (mul_nonneg p.Bp.le p.y0)
      (mul_le_mul p.Bhi p.yhi (by positivity) p.Bp.le) p.Rp p.Rlo) _
  have u : 0 ≤ 1+z.B*z.y/z.R :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg p.Bp.le p.y0) p.Rp.le)
  have w : 0 ≤ Slice.failure m r/Slice.failure (m+1) r-1 :=
    (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (add_pos one_pos p.Xp)).le).trans p.ratio_low
  rw [weight_change p.hm2 p.hr]
  apply le_trans (mul_le_mul h p.ratio_high w u)
  change _ ≤ xParam m^2*((1+z.B*z.y/z.R)/(2*(1-z.X)-z.X*z.X))
  exact le_of_eq (by ring)

theorem epsilon_one (n : ℕ) : excessB (actual n m r) ≤ xParam m^2 :=
  (p.epsilon n).trans (mul_le_of_le_one_right (sq_nonneg _) p.zu.le)

theorem zeta_eq (pop : n = (m+1)*r-1) :
    (actual n m r).zeta = excessB (actual n m r)*gap m r/xParam m := by
  dsimp only [actual,excessB]
  rw [rate_eq p.hm2 p.hr pop,div_div_eq_mul_div]
  ring

theorem zeta_hi (pop : n = (m+1)*r-1) : (actual n m r).zeta ≤ xParam m*z.Z := by
  rw [p.zeta_eq pop,div_le_iff₀ p.pos]
  linarith only [(mul_le_of_le_one_right (p.epsilon0 n) p.du).trans (p.epsilon n)]

theorem zeta_lo (pop : n = (m+1)*r-1) : xParam m*z.Z₀ ≤ (actual n m r).zeta := by
  have h : 1+z.b₀*z.Y/z.U ≤ 1+lowWeight m r*(1/(r:ℝ))/Ordered.Sections.R r :=
    add_le_add_right (div_le_div₀ (mul_nonneg p.big.le (by positivity))
      (mul_le_mul p.bmin p.ylo p.Y0 p.big.le) p.R0 p.Rhi) _
  have u := add_nonneg zero_le_one (div_nonneg (mul_nonneg p.bp.le p.Y0) p.Up.le)
  have t := div_nonneg (sq_nonneg (xParam m)) (mul_pos (by norm_num : (0:ℝ) < 2)
    (add_pos one_pos p.Xp)).le
  have w := mul_le_mul h p.ratio_low t (u.trans h)
  rw [p.zeta_eq pop,le_div_iff₀ p.pos,weight_change p.hm2 p.hr]
  apply le_trans _ (mul_le_mul w p.d p.d0.le ((mul_nonneg u t).trans w))
  change xParam m*(z.d*(1+z.b₀*z.Y/z.U)/(2*(1+z.X)))*xParam m ≤ _
  exact le_of_eq (by ring)

end Place

#print axioms Place.ratio_high
#print axioms Place.weight_change
#print axioms Place.epsilon
#print axioms Place.zeta_hi
#print axioms Place.zeta_lo
end Erdos1020.Slice.LinkPrice
