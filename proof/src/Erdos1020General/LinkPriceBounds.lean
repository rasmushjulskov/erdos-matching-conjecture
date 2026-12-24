import Erdos1020General.LinkPricePlace
import Erdos1020General.LinkPriceSample
import Erdos1020General.PeakMultiplier

/-! Common sign information used below, including the guards on the
last-label coefficient and the size of the upper deletion parameter. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}

namespace Edges
variable (p : Edges z)
include p

theorem xp1 : z.X < 1 := p.X1.trans_lt (by norm_num)
theorem xgap : 0 < 1-z.X := sub_pos.mpr p.xp1
theorem y0 : 0 ≤ z.y := p.Y0.trans p.ys
theorem Rp : 0 < z.R := sub_pos.mpr (p.y1.trans_lt (by norm_num : (1:ℝ)/3 < 1))
theorem Ru : z.R ≤ z.U := sub_le_sub_left p.ys _
theorem Up : 0 < z.U := p.Rp.trans_le p.Ru
theorem U1 : z.U ≤ 1 := sub_le_self _ p.Y0
theorem R1 : z.R ≤ 1 := p.Ru.trans p.U1
theorem bb : 0 < z.b := p.bp.trans_le p.bl
theorem bB : z.b₀ ≤ z.B := p.bl.trans p.bh
theorem Bp : 0 < z.B := p.bb.trans_le p.bh
theorem B1 : z.B < 1 := p.Bu.trans (by norm_num : (3:ℝ)/8 < 1)
theorem A0 : 0 < z.A₀ := sub_pos.mpr p.B1
theorem a0 : 0 < z.a₀ := sub_pos.mpr (p.bh.trans_lt p.B1)
theorem aw : z.a₀ ≤ z.ap := sub_le_sub_left p.bl _
theorem app : 0 < z.ap := p.a0.trans_le p.aw
theorem ap1 : z.ap ≤ 1 := sub_le_self 1 p.bp.le
theorem al0 : 0 < z.al₀ := one_pos.trans_le p.a1
theorem alw : z.al₀ ≤ z.al := p.il.trans p.ih
theorem alpha : 0 < z.al := p.al0.trans_le p.alw
theorem drift : 0 < z.Z := p.zp.trans_le p.zs
theorem tp : 0 < z.th := p.th0.trans_le p.th1
theorem xip : 0 < z.xi := mul_pos p.Xp p.tp
theorem xiu : z.xi < 1 := by linarith only [p.xi]
theorem one : 1 ≤ z.F := le_add_of_nonneg_right (mul_pos p.Xp p.Up).le
theorem fp : 0 < z.F := one_pos.trans_le p.one
theorem c0 : 0 < z.c := div_pos (mul_pos p.Xp p.Up) p.d2
theorem rho : 0 < z.ρ := div_pos p.Xp p.d0
theorem uv : z.el ≤ z.ef := p.mid.le.trans p.end0.le
theorem u0 : 0 < z.u := sub_pos.mpr (p.uv.trans_lt p.end1)
theorem u1 : z.u ≤ 1 := sub_le_self _ p.e0.le
theorem slope : 0 ≤ z.slope :=
  div_nonneg (add_nonneg (one_div_pos.mpr p.bp).le (div_nonneg p.y0 p.Rp.le)) (by norm_num : (0:ℝ) ≤ 2)
theorem d1 : z.d ≤ 1 := sub_le_self 1 (mul_nonneg p.Xp.le p.y0)
theorem q0 (l : 0 ≤ e) : 1 ≤ z.q e :=
  le_add_of_nonneg_right (mul_nonneg (mul_pos p.al0 p.xgap).le l)

end Edges

namespace Place
variable (p : Place m r z)
include p

theorem hm2 : 2 ≤ m := (by decide : 2 ≤ 49).trans p.hm
theorem hm3 : 3 ≤ m := (by decide : 3 ≤ 49).trans p.hm
theorem pos : 0 < xParam m := x_pos p.hm2
theorem Rlo : z.R ≤ Ordered.Sections.R r := by rw [R_eq p.hr]; exact sub_le_sub_left p.yhi _
theorem Rhi : Ordered.Sections.R r ≤ z.U := by rw [R_eq p.hr]; exact sub_le_sub_left p.ylo _
theorem R0 : 0 < Ordered.Sections.R r := p.Rp.trans_le p.Rlo
theorem d : z.d ≤ gap m r :=
  sub_le_sub_left (mul_le_mul p.x p.yhi (by positivity) p.Xp.le) _
theorem dg : 0 < gap m r := p.d0.trans_le p.d
theorem du : gap m r ≤ 1 := sub_le_self 1 (mul_nonneg p.pos.le (by positivity))
theorem second : z.d₂ ≤ gap2 m r := by
  change 1-2*z.X*z.y ≤ 1-2*xParam m*(1/(r:ℝ))
  have px := p.Xp
  gcongr
  · exact p.x
  exact p.yhi
theorem third : z.d₃ ≤ Peak.gap3 m r := by
  change 1-3*z.X*z.y ≤ 1-3*xParam m*(1/(r:ℝ))
  have px := p.Xp
  gcongr
  · exact p.x
  exact p.yhi
theorem lowB : lowWeight (m+1) r ≤ lowWeight m r :=
  weight_decreasing p.hm2 p.hr (by omega)
theorem bmin : z.b₀ ≤ lowWeight m r := p.blo.trans p.lowB
theorem bpos : 0 < lowWeight (m+1) r := p.bp.trans_le p.blo
theorem big : 0 < lowWeight m r := p.bpos.trans_le p.lowB
theorem F : Ordered.Sections.factor m r ≤ z.F :=
  add_le_add_right (mul_le_mul p.x p.Rhi p.R0.le p.Xp.le) _
theorem F1 : 1 ≤ Ordered.Sections.factor m r :=
  le_add_of_nonneg_right (mul_pos p.pos p.R0).le
theorem rate (pop : n = (m+1)*r-1) : Slice.rate n r ≤ z.ρ := by
  rw [rate_eq p.hm2 p.hr pop]
  exact div_le_div₀ p.Xp.le p.x p.d0 p.d
theorem scale (pop : n = (m+1)*r-1) : lo r (n-r) ≤ z.c := by
  rw [lo_eq p.hm2 p.hr pop]
  exact div_le_div₀ (mul_pos p.Xp p.Up).le (mul_le_mul p.x p.Rhi p.R0.le p.Xp.le) p.d2 p.second

end Place

#print axioms Edges.q0
#print axioms Place.second
#print axioms Place.rate
#print axioms Place.scale
end Erdos1020.Slice.LinkPrice
