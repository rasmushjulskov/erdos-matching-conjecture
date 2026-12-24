import Erdos1020General.PeakBand

/-! Read the common band bounds in the same normalization as the section inequalities. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ}

namespace SetUp
variable (p : SetUp i m r g z)
include p

theorem ymin : z.Y ≤ 1/(r:ℝ) := p.cut.y0.trans_le p.band.ys
theorem ymax : 1/(r:ℝ) ≤ z.y := p.band.yt.trans_eq p.cut.y.symm
theorem Y0 : 0 ≤ z.Y := p.cut.y0.symm ▸ sub_nonneg.mpr p.band.e.u1
theorem yp : 0 < z.y := lt_of_lt_of_le (by have := p.band.hr; positivity) p.ymax
theorem yo : z.Y ≤ z.y := p.ymin.trans p.ymax
theorem y1 : z.y ≤ 1/2 := by rw [p.cut.y]; linarith only [p.cut.u3]
theorem B0 : 0 < g.B := p.band.b0.trans_le p.band.e.be
theorem B1 : g.B < 1 := p.cut.a1.trans_lt (by norm_num)
theorem amin : 0 < 1-g.B := sub_pos.mpr p.B1
theorem amax : 0 < 1-g.b := p.amin.trans_le (sub_le_sub_left p.band.e.be _)
theorem epi : z.e₀ ≤ eMin (m+1) r := by
  have t := p.band.left
  rw [← p.cut.y0] at t
  exact p.cut.el.trans t
theorem epf : eMin (m+1) r ≤ z.e₁ := by
  have t := p.band.right
  rw [← p.cut.y] at t
  exact t.trans p.cut.eh
theorem floor (q : Scene m r M T G H) : z.v₀ ≤ energy m r G H := by
  have h : 0 ≤ 1-z.e₁ := by linarith only [p.cut.e1]
  apply p.cut.vl.trans
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 211/250)) q.variance_floor
  exact fraction (pow_le_pow_left₀ h (sub_le_sub_left p.epf _) 2) (sq_nonneg _)
    p.band.R0 p.band.upper

theorem N : Ordered.Sections.factor m r ≤ z.N :=
  le_trans (add_le_add_right (mul_le_mul p.band.xmax p.band.upper p.band.R0.le (by norm_num)) 1)
    p.cut.nn
theorem N1 : 1 ≤ z.N := (Low.factor_one m r).trans p.N

theorem infl (f : Frame m r M T) : inflation n r ≤ z.f := by
  have eq : inflation n r = 1+rate n r*Ordered.Sections.R r := by
    have hr := f.hr
    have k : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have t : (r:ℝ) < n := by exact_mod_cast f.within
    have v := sub_pos.mpr t
    rw [inflation,rate,Nat.cast_sub f.within.le,Ordered.Sections.R,
      Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    field_simp
    ring
  rw [eq]
  apply le_trans _ p.cut.ff
  rw [← div_mul_eq_mul_div]
  exact add_le_add_right (mul_le_mul (p.band.rate_bound f.ground) p.band.upper
    p.band.R0.le (div_nonneg (by norm_num) p.band.s.dp.le)) _

theorem rho (f : Frame m r M T) : rate n r ≤ z.ρ := (p.band.rate_bound f.ground).trans p.cut.rho

theorem charge_infl (f : Frame m r M T) (a : Fin n) : inflation (ground a).card (r-1) ≤ z.f := by
  have hr := f.hr
  have c := f.within
  have h : (0:ℝ) ≤ n-r := sub_nonneg.mpr (by exact_mod_cast c.le)
  apply le_trans _ (p.infl f)
  rw [inflation,inflation,ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one,show (n:ℝ)-1-(r-1) = n-r by ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) h

end SetUp

end Test

#print axioms Test.SetUp.floor
#print axioms Test.SetUp.infl
#print axioms Test.SetUp.charge_infl
end Erdos1020.Slice.Traces.Peak
