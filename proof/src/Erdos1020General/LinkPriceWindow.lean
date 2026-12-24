import Erdos1020General.LinkPriceDrift

/-! Real parameters at a single excess. The interval bounds are uniform
in matching size and rank. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}

structure Window (z : Axis ℝ) (f : Factors ℝ) (e : ℝ) : Prop extends Edges z where
  g : Regular f e
  l : z.el ≤ e
  h : e ≤ z.ef
  x : f.x ≤ z.X
  ylo : z.Y ≤ f.y
  yhi : f.y ≤ z.y
  blo : z.b₀ ≤ f.b
  bhi : f.b ≤ z.b
  Bhi : f.B ≤ z.B
  near : z.I - f.x*z.slope ≤ 1/f.b - 1
  eps : excessB f ≤ f.x^2*z.Z
  zlo : f.x*z.Z₀ ≤ f.zeta
  zhi : f.zeta ≤ f.x*z.Z
  d : z.d ≤ f.d
  F : f.F ≤ z.F
  rhoH : f.rho ≤ z.ρ
  cH : f.c ≤ z.c
  thL : z.th₀ ≤ f.theta
  thH : f.theta ≤ z.th
  xib : f.xi ≤ z.xi
  eqR : f.R = 1-f.y
  eqd : f.d = 1-f.x*f.y
  eqF : f.F = 1+f.x*f.R
  eqc : f.c = f.x*f.R/(1-2*f.x*f.y)
  eqρ : f.rho = f.x/f.d
  eqθ : f.theta = (1-f.B*f.R)/(1-f.x*f.R)

namespace Place
variable (p : Place m r z)
include p

theorem angle : z.th₀ ≤ theta m r ∧ theta m r ≤ z.th := by
  let R := Ordered.Sections.R r
  have x : xParam m*R ≤ z.X*z.U := mul_le_mul p.x p.Rhi p.R0.le p.Xp.le
  have d := sub_le_sub_left x 1
  have a : z.th₀ ≤ 1-lowWeight m r*R :=
    sub_le_sub_left (mul_le_mul p.Bhi p.Rhi p.R0.le p.Bp.le) _
  have b : 1-lowWeight m r*R ≤ 1-z.b₀*z.R :=
    sub_le_sub_left (mul_le_mul p.bmin p.Rlo p.Rp.le p.big.le) _
  refine ⟨le_trans a ?_,div_le_div₀ ((p.th0.le.trans a).trans b) b p.xp d⟩
  apply le_div_iff₀ (p.xp.trans_le d) |>.mpr
  exact mul_le_of_le_one_right (p.th0.le.trans a) (sub_le_self 1 (mul_pos p.pos p.R0).le)

theorem weighted : xi m r ≤ z.xi :=
  mul_le_mul p.x p.angle.2 (p.th0.trans_le p.angle.1).le p.Xp.le

theorem saving_pos (n : ℕ) (l : z.el ≤ e) : 0 ≤ (actual n m r).pi e := by
  have b : 0 < 1-lowWeight (m+1) r := p.a0.trans_le (sub_le_sub_left p.bhi 1)
  have w := (mul_le_of_le_one_right b.le (sub_le_self _ (p.e0.le.trans l))).trans
    (sub_le_self _ p.bpos.le)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1/(r:ℝ))
    (one_pos.le.trans p.F1)) b.le) (sub_nonneg.mpr w)

theorem regular (pop : n = (m+1)*r-1) (l : z.el ≤ e) (h : e ≤ z.ef) :
    Regular (actual n m r) e := by
  have v : 2*xi m r ≤ 1 := (mul_le_mul_of_nonneg_left p.weighted (by norm_num)).trans p.xi.le
  refine ⟨basic p.hm2 p.hr pop,p.e0.le.trans l,h.trans_lt p.end1,p.F1,p.lowB,
    p.epsilon_one n,p.saving_pos n l,p.th0.trans_le p.angle.1,v,?_⟩
  change 0 ≤ 2*(1-lowWeight m r)-1
  linarith only [p.Bhi,p.Bu]

theorem window (pop : n = (m+1)*r-1) (l : z.el ≤ e) (h : e ≤ z.ef) :
    Window z (actual n m r) e :=
  ⟨p.toEdges,p.regular pop l h,l,h,p.x,p.ylo,p.yhi,p.blo,p.bhi,p.Bhi,p.near,
   p.epsilon n,p.zeta_lo pop,p.zeta_hi pop,p.d,p.F,p.rate pop,p.scale pop,p.angle.1,p.angle.2,p.weighted,
   R_eq p.hr,rfl,rfl,lo_eq p.hm2 p.hr pop,rate_eq p.hm2 p.hr pop,rfl⟩

end Place

#print axioms Place.angle
#print axioms Place.regular
#print axioms Place.window
end Erdos1020.Slice.LinkPrice
