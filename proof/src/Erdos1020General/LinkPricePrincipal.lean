import Erdos1020General.LinkPriceParameters

/-! The derivative estimate in (8) via an exact divided difference.
The sign of the distance from the reference ratio is not assumed. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}

def principal {α : Type} [OfNat α 1] [Add α] [Sub α] [Mul α] [Div α] (l R e : α) :=
  l*l*(e+R*(1-e)/(1+l))-1-l*e

def Axis.loss {α : Type} [OfNat α 1] [OfNat α 2] [Add α] [Sub α] [Mul α] [Div α]
    (z : Axis α) (e : α) :=
  z.slope*((2*z.al-1)*e+z.U*(1-e)*(1-z.b₀*z.b₀))

def derivative (i a R e : ℝ) :=
  (i+a-1)*e+R*(1-e)*(1-1/(1+i)*(1/(1+a)))

theorem divided {i a R e : ℝ} (hi : 0 < i) (ha : 0 < a) :
    principal i R e-principal a R e = (i-a)*derivative i a R e := by
  unfold principal derivative
  field_simp
  ring

namespace Window
variable (p : Window z f e)
include p

theorem inverse : 1/(1+ratio f) = f.b := by
  rw [p.ratio_eq,add_sub_cancel,one_div_one_div]

theorem ref : z.b₀ ≤ 1/(1+z.I) ∧ 1/(1+z.I) ≤ 1 := by
  have g : 0 < z.I := p.al0.trans_le p.il
  have h : 1+z.I ≤ 1/z.b₀ := by
    have d : z.I ≤ 1/z.b₀-1 := p.ih
    linarith only [d]
  have t := one_div_le_one_div_of_le (by positivity) h
  rw [one_div_one_div] at t
  exact ⟨t,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem derivative_range :
    0 ≤ derivative z.I (ratio f) z.R e ∧
    derivative z.I (ratio f) z.R e ≤ (2*z.al-1)*e+z.U*(1-e)*(1-z.b₀*z.b₀) := by
  unfold derivative
  rw [p.inverse]
  have u := mul_le_mul p.ref.1 p.blo p.bp.le (p.bp.le.trans p.ref.1)
  have w : 0 ≤ 1-1/(1+z.I)*f.b := sub_nonneg.mpr
    ((mul_le_of_le_one_left p.g.b0.le p.ref.2).trans (sub_pos.mp p.g.b1).le)
  have l := mul_pos p.Rp p.ulo
  refine ⟨add_nonneg (mul_nonneg ?_ p.g.e0) (mul_nonneg l.le w),?_⟩
  · linarith only [p.a1R,p.a1,p.il]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [p.alH,p.ih]) p.g.e0)
    (mul_le_mul (mul_le_mul_of_nonneg_right p.Ru p.ulo.le)
      (sub_le_sub_left u 1) w (mul_pos p.Up p.ulo).le)

theorem principal_bound :
    principal z.I z.R e-f.x*z.loss e ≤ principal (ratio f) f.R e := by
  have a : 0 < z.I := p.al0.trans_le p.il
  have g : z.I-ratio f ≤ f.x*z.slope := by linarith only [p.alN]
  obtain ⟨l,h⟩ := p.derivative_range
  have w := mul_le_mul g h l (mul_nonneg p.g.x0.le p.slope)
  rw [← divided a p.a0R] at w
  have u : principal (ratio f) z.R e ≤ principal (ratio f) f.R e := by
    have v := p.a0R
    have j := p.ulo
    unfold principal
    gcongr
    exact p.Rlo
  rw [Axis.loss]
  linarith only [w,u]

end Window

#print axioms divided
#print axioms Window.derivative_range
#print axioms Window.principal_bound
end Erdos1020.Slice.LinkPrice
