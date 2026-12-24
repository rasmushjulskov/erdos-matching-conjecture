import Erdos1020General.LinkPriceChargeLower

/-! The retained lower drift is a positive contribution. Bound its
multiplier before applying the lower rate. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}

def Axis.slack {α : Type} [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 10] [Add α] [Sub α] [Mul α] [Div α] (z : Axis α) (e Γ : α) :=
  z.Z₀/z.b*(1+z.b₀*e-z.xi*(1+e-z.a₀*(1-e)))
  -Γ/z.b₀-z.th*(z.al*z.al)*z.c*e/(1-z.c)

namespace Window
variable (p : Window z f e)
include p

theorem drift_factor :
    0 ≤ 1+z.b₀*e-z.xi*(1+e-z.a₀*(1-e)) ∧
    1+z.b₀*e-z.xi*(1+e-z.a₀*(1-e)) ≤
      1+f.B*e-f.xi*(1+e-mass f e) := by
  have n : 0 ≤ 1+e-mass f e := by linarith only [p.h1,p.g.e0]
  have z₁ := mul_le_mul p.xib (sub_le_sub_left p.massL (1+e)) n p.xip.le
  have h : 1+e-z.a₀*(1-e) ≤ 2 := by linarith only [p.g.e1,(mul_pos p.a0 p.ulo).le]
  have u := mul_le_mul_of_nonneg_left h p.xip.le
  exact ⟨by linarith only [u,p.xi,mul_nonneg p.bp.le p.g.e0],
    sub_le_sub (add_le_add_right (mul_le_mul_of_nonneg_right p.Bmin p.g.e0) _) z₁⟩

theorem slack_end :
    f.theta*((1-f.B)/f.b)^2*f.c*(e-f.pi e)/(1-f.c) ≤ z.th*z.al^2*z.c*e/(1-z.c) := by
  have n := div_pos p.g.B1 p.g.b0
  have h := mul_le_mul p.thH (pow_le_pow_left₀ n.le p.alphaA 2) (sq_nonneg _) p.tp.le
  have g := mul_le_mul h p.cH p.g.c0.le (mul_nonneg p.tp.le (sq_nonneg _))
  have a := mul_pos (mul_pos p.g.theta (pow_pos n 2)) p.g.c0
  exact div_le_div₀ (mul_nonneg (a.le.trans g) p.g.e0)
    ((mul_le_mul_of_nonneg_left (sub_le_self _ p.g.saving) a.le).trans
      (mul_le_mul_of_nonneg_right g p.g.e0)) (sub_pos.mpr p.c1) (sub_le_sub_left p.cH 1)

theorem slack_lower {Γ : ℝ} (g : 0 ≤ Γ) : z.slack e Γ ≤ slackPart f e Γ := by
  have w : z.Z₀/z.b ≤ f.zeta/(f.x*f.b) := by
    rw [← div_div]
    exact div_le_div₀ (div_pos p.zpos p.g.x0).le ((le_div_iff₀' p.g.x0).mpr p.zlo) p.g.b0 p.bhi
  have r := mul_le_mul w p.drift_factor.2 p.drift_factor.1 (div_pos p.zpos (mul_pos p.g.x0 p.g.b0)).le
  have s := div_le_div₀ g (mul_le_of_le_one_left g (sub_le_self 1 p.xi0.le)) p.bp p.blo
  unfold Axis.slack slackPart
  rw [← sq z.al]
  exact sub_le_sub (sub_le_sub r s) p.slack_end

end Window

#print axioms Window.drift_factor
#print axioms Window.slack_end
#print axioms Window.slack_lower
end Erdos1020.Slice.LinkPrice
