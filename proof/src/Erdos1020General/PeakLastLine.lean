import Erdos1020General.LinkPriceMeanBound

/-! The lower comparison for the last label when the variance is known
to be below L(1-e). This replaces the three fees of LINKPRICE by one
affine level v.L+v.s(e-z.el). See UNIFORM-BOUNDS, last label. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice.Near
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ} {c : LineData ℝ}

structure Cap (α : Type) where
  L : α
  s : α
  eh : α

def Cap.read (v : Cap Wire) : Cap ℝ := ⟨v.L.value,v.s.value,v.eh.value⟩

section
variable {α : Type} [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 10] [Add α] [Sub α] [Mul α] [Div α]

def Cap.level (v : Cap α) (z : Axis α) (e : α) := v.L+v.s*(e-z.el)

def lead (z : Axis α) (v : Cap α) (e : α) :=
  z.al₀*e+z.a₀*z.R*(1-e)-(v.level z e+z.x2*(z.al+z.x4))/z.al₀

def toll (z : Axis α) (v : Cap α) (e : α) :=
  z.th₀*v.L/z.al+(1-z.xi)*z.A₀/z.ap*z.Z₀-z.y*z.al*(e+z.b*z.U*(1-e))
    -z.X*z.Z-z.U*z.th*z.al*(1-e)-z.th*z.al*z.c*e/(1-z.c)
end

structure Line (z : Axis ℝ) (v : Cap ℝ) (c : LineData ℝ) : Prop where
  gp : 0 < c.G
  dp : 0 < c.d
  lp : 0 < v.L
  sp : 0 ≤ v.s
  end1 : v.eh < 27/100
  spread : z.ap*v.eh ≤ z.a₀*(1-v.eh)
  gl : c.base z z.el ≤ lead z v z.el
  gr : c.base z v.eh ≤ lead z v v.eh
  tl : c.base z z.el ≤ lead z v z.el+z.X*toll z v z.el
  tr : c.base z v.eh ≤ lead z v v.eh+z.X*toll z v v.eh

open scoped Arithmetic in
def checkLine (z : Axis Wire) (v : Cap Wire) (c : LineData Wire) : Check :=
  (0 <ₒ c.G) &&ₒ
  (0 <ₒ c.d) &&ₒ
  (0 <ₒ v.L) &&ₒ
  (0 ≤ₒ v.s) &&ₒ
  (v.eh <ₒ 27/100) &&ₒ
  (z.ap*v.eh ≤ₒ z.a₀*(1-v.eh)) &&ₒ
  (c.base z z.el ≤ₒ lead z v z.el) &&ₒ
  (c.base z v.eh ≤ₒ lead z v v.eh) &&ₒ
  (c.base z z.el ≤ₒ lead z v z.el+z.X*toll z v z.el) &&ₒ
  (c.base z v.eh ≤ₒ lead z v v.eh+z.X*toll z v v.eh)

set_option maxHeartbeats 1500000 in
theorem Line.sound (z : Axis Wire) (v : Cap Wire) (c : LineData Wire)
    (a : (checkLine z v c).claim) : Line z.read v.read c.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

/-- The upper estimate obtained directly from v ≤ K(1-e). -/
def limit (f : Factors ℝ) (e K : ℝ) :=
  f.b*(K+f.x^2*(ratio f+f.x^4))-f.mu e*f.zeta

def rest (f : Factors ℝ) (e K : ℝ) :=
  (ratio f)^2*(e+f.b*f.R*(1-e))+
    f.x*(-f.y*(ratio f)^2*(e+f.b*f.R*(1-e))-f.d*(ratio f)^2*f.R*f.theta*(1-e))
    -excessB f*(f.d*ratio f*(1-f.R*mass f e))
    -(1-f.xi)*(K+f.x^2*(ratio f+f.x^4))
    +f.zeta/f.b*((1-f.xi)*f.mu e+f.xi*(mass f e-(1-f.B)*e))
    -f.x*(f.theta*((1-f.B)/f.b)^2*f.c*(e-f.pi e)/(1-f.c))

section
variable (p : Window z f e)
include p

theorem cancel (K : ℝ) :
    gamma f e-(1-f.xi)*((1-e)*limit f e K) = f.b*(1-e)*rest f e K := by
  unfold rest
  rw [← p.main_id]
  have b := p.g.b0
  have c := sub_pos.mpr p.g.c1
  unfold gamma limit
  dsimp only [mass,bill,ratio]
  rw [p.g.xi]
  field_simp
  ring

variable {v : Cap ℝ}

theorem kept_sum (h : e ≤ v.eh) (s : z.ap*v.eh ≤ z.a₀*(1-v.eh)) :
    0 ≤ mass f e-(1-f.B)*e := by
  have a := mul_le_mul (p.AH.trans p.aH) h p.g.e0 p.app.le
  have b := (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) p.a0.le).trans p.massL
  linarith only [a,b,s]

theorem retained (h : e ≤ v.eh) (s : z.ap*v.eh ≤ z.a₀*(1-v.eh)) :
    ratio f*(f.x*((1-z.xi)*z.A₀/z.ap*z.Z₀)) ≤
      f.zeta/f.b*((1-f.xi)*f.mu e+f.xi*(mass f e-(1-f.B)*e)) := by
  have k := mul_nonneg p.xi0.le (kept_sum p h s)
  have m : z.A₀ ≤ f.mu e := by
    change _ ≤ 1-f.B+(f.B-f.b)*(1-e)
    linarith only [p.AL,mul_nonneg (sub_nonneg.mpr p.g.order) p.ulo.le]
  have A : 0 < z.A₀ := by
    have h := p.Bu
    change 0 < 1-z.B
    linarith only [h]
  have i := mul_le_mul (sub_le_sub_left p.xib 1) m A.le p.xi1.le
  have j := i.trans (le_add_of_nonneg_right k)
  have x := sub_pos.mpr (p.xib.trans_lt p.xiu)
  have a : 0 < 1-z.xi := sub_pos.mpr p.xiu
  have b := p.g.b0
  have q : ratio f/z.ap ≤ 1/f.b := by
    rw [ratio,div_div,div_le_div_iff₀ (mul_pos b p.app) b]
    linarith only [mul_le_mul_of_nonneg_right p.aH b.le]
  have w := mul_le_mul p.zlo j (mul_pos a A).le p.zpos.le
  have t := mul_le_mul q w (mul_nonneg (mul_pos p.g.x0 p.zp).le (mul_pos a A).le)
    (one_div_pos.mpr b).le
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [t]

theorem leading {K : ℝ} (l : v.L ≤ K) (h : 0 < v.L) :
    (1-f.xi)*(K+f.x^2*(ratio f+f.x^4)) ≤
      ratio f*((K+z.x2*(z.al+z.x4))/z.al₀-f.x*(z.th₀*v.L/z.al)) := by
  have a := p.al0
  have j : 0 ≤ ratio f+f.x^4 := add_nonneg p.a0R.le (pow_nonneg p.g.x0.le 4)
  have w := mul_le_mul p.x2 (add_le_add p.alH p.x4) j ((sq_nonneg _).trans p.x2)
  have n : 0 ≤ K+z.x2*(z.al+z.x4) :=
    add_nonneg (h.le.trans l) ((mul_nonneg (sq_nonneg _) j).trans w)
  have t : K+z.x2*(z.al+z.x4) ≤ ratio f*((K+z.x2*(z.al+z.x4))/z.al₀) := by
    rw [mul_div_assoc',le_div_iff₀ a,mul_comm]
    exact mul_le_mul_of_nonneg_right p.alL n
  have y : ratio f*(f.x*(z.th₀*v.L/z.al)) ≤ f.xi*K := by
    have r := mul_le_mul ((div_le_one p.alpha).mpr p.alH)
      (mul_le_mul p.thL l h.le p.g.theta.le) (mul_pos p.th0 h).le one_pos.le
    have w := mul_le_mul_of_nonneg_left r p.g.x0.le
    rw [p.g.xi]
    simp only [div_eq_mul_inv] at w ⊢
    linarith only [w]
  have q := mul_nonneg p.xi0.le (mul_nonneg (sq_nonneg f.x) j)
  linarith only [t,y,w,q]

theorem bill_part :
    f.theta*((1-f.B)/f.b)^2*f.c*(e-f.pi e)/(1-f.c) ≤
      ratio f*(z.th*z.al*z.c*e/(1-z.c)) := by
  have n := div_pos p.g.B1 p.g.b0
  have a : ((1-f.B)/f.b)^2 ≤ ratio f*z.al := by
    rw [sq]
    exact mul_le_mul (div_le_div_of_nonneg_right p.AH p.g.b0.le) p.alphaA n.le p.a0R.le
  have h := mul_le_mul p.thH a (sq_nonneg _) p.tp.le
  have g := mul_le_mul h p.cH p.g.c0.le (mul_nonneg p.tp.le (mul_pos p.a0R p.alpha).le)
  have j := mul_pos (mul_pos p.g.theta (pow_pos n 2)) p.g.c0
  refine (div_le_div₀ (mul_nonneg (j.le.trans g) p.g.e0)
    ((mul_le_mul_of_nonneg_left (sub_le_self _ p.g.saving) j.le).trans
      (mul_le_mul_of_nonneg_right g p.g.e0)) (sub_pos.mpr p.c1)
      (sub_le_sub_left p.cH 1)).trans_eq ?_
  ring

theorem charge_part :
    f.x*(f.y*(ratio f)^2*(e+f.b*f.R*(1-e))+f.d*(ratio f)^2*f.R*f.theta*(1-e))
      +excessB f*(f.d*ratio f*(1-f.R*mass f e)) ≤
    ratio f*(f.x*(z.y*z.al*(e+z.b*z.U*(1-e))+z.X*z.Z+z.U*z.th*z.al*(1-e))) := by
  have k := mul_le_mul_of_nonneg_right (mul_le_mul p.bhi p.Rhi p.R0.le p.bb.le) p.ulo.le
  have w := mul_le_mul (mul_le_mul p.yhi p.alH p.a0R.le p.y0) (add_le_add_right k e)
    (add_nonneg p.g.e0 (mul_pos (mul_pos p.g.b0 p.R0) p.ulo).le) (mul_nonneg p.y0 p.alpha.le)
  have s := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
      ((mul_le_of_le_one_left p.a0R.le p.du).trans p.alH) p.Rhi p.R0.le p.alpha.le)
    p.thH p.g.theta.le (mul_pos p.alpha p.Up).le) p.ulo.le
  have n : 0 ≤ 1-f.R*mass f e :=
    sub_nonneg.mpr ((mul_le_of_le_one_left p.mass0.le p.Rmax).trans p.h1)
  have i := mul_le_mul p.du (sub_le_self 1 (mul_pos p.R0 p.mass0).le) n one_pos.le
  have y := mul_le_mul p.epsZ i (mul_nonneg p.dg.le n) (mul_pos p.g.x0 (mul_pos p.Xp p.drift)).le
  have t := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add w s)
    p.g.x0.le) y) p.a0R.le
  linarith only [t]

theorem rest_lower (d : Line z v c) (h : e ≤ v.eh) :
    ratio f*(lead z v e+f.x*toll z v e) ≤ rest f e (v.level z e) := by
  have l : v.L ≤ v.level z e :=
    le_add_of_nonneg_right (mul_nonneg d.sp (sub_nonneg.mpr p.l))
  have a := leading p l d.lp
  have r := retained p h d.spread
  have b := mul_le_mul_of_nonneg_left (bill_part p) p.g.x0.le
  have q := charge_part p
  have u := mul_le_mul_of_nonneg_right (mul_le_mul p.aL p.Rlo p.Rp.le p.g.b1.le) p.ulo.le
  have t := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right p.alL p.g.e0) u) p.a0R.le
  have i : ratio f*f.b = 1-f.b := div_mul_cancel₀ _ p.g.b0.ne'
  have j : (ratio f)^2*(e+f.b*f.R*(1-e)) = ratio f*(ratio f*e+(1-f.b)*f.R*(1-e)) := by
    rw [← i]
    ring
  unfold rest
  rw [j]
  unfold lead toll
  linarith only [a,r,b,q,t]

end

theorem flat_lead (z : Axis ℝ) (v : Cap ℝ) : Flat (lead z v) := by
  intro x y t
  dsimp only [lead,Cap.level]
  ring

theorem flat_toll (z : Axis ℝ) (v : Cap ℝ) : Flat (toll z v) := by
  intro x y t
  dsimp only [toll]
  ring

namespace Line
variable {v : Cap ℝ} (d : Line z v c)
include d

theorem positive (l : z.el ≤ e) : 0 < c.base z e :=
  add_pos_of_pos_of_nonneg d.gp (mul_nonneg d.dp.le (sub_nonneg.mpr l))

theorem combine (p : Window z f e) (h : e ≤ v.eh) :
    c.base z e ≤ lead z v e+f.x*toll z v e := by
  have t : Flat (c.base z) := by
    intro x y a
    unfold LineData.base
    ring
  have g := affine_le t (flat_lead z v) p.l h d.gl d.gr
  have w : Flat (fun u => lead z v u+z.X*toll z v u) := by
    intro x y a
    dsimp only
    rw [flat_lead,flat_toll]
    ring
  have k := affine_le t w p.l h d.tl d.tr
  rcases le_total (toll z v e) 0 with l|l
  · exact k.trans (add_le_add_right (mul_le_mul_of_nonpos_right p.x l) _)
  exact g.trans (le_add_of_nonneg_right (mul_nonneg p.g.x0.le l))

theorem standard (p : Window z f e) (h : e ≤ v.eh) :
    carry f/f.F*(mass f e*c.base z e) ≤
      gamma f e-(1-f.xi)*((1-e)*limit f e (v.level z e)) := by
  rw [cancel p]
  have a := (mul_le_mul_of_nonneg_left (d.combine p h) p.a0R.le).trans (rest_lower p d h)
  have w := mul_le_mul_of_nonneg_left a (mul_pos p.g.b0 p.ulo).le
  refine (mul_le_of_le_one_left (mul_pos p.mass0 (d.positive p.l)).le
    ((div_le_one p.g.F).mpr p.kept_F)).trans ?_
  rw [← p.mass_id]
  linarith only [w]

end Line

#print axioms Line.sound
#print axioms cancel
#print axioms rest_lower
#print axioms Line.standard
end Erdos1020.Slice.LinkPrice.Near
