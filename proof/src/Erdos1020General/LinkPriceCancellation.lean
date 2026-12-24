import Erdos1020General.LinkPricePrincipal
import Erdos1020General.LinkPriceBudget

/-! Exact cancellation of the order-zero terms in (8). No numerical
bounds occur in the identity. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}

def core (f : Factors ℝ) (e : ℝ) :=
  f.d*ratio f*((1-f.B)/f.b-f.theta*ratio f*(1-e))-(1-f.xi)*f.q e

def chargePart (f : Factors ℝ) (e : ℝ) :=
  -f.y*(ratio f)^2*(e+f.b*f.R*(1-e))-f.d*(ratio f)^2*f.R*f.theta*(1-e)
  -excessB f/f.x*(f.d*ratio f*(1-f.R*mass f e)+1-e*f.d/f.F)
  +ratio f*e/f.F+f.theta*f.q e

def slackPart (f : Factors ℝ) (e Γ : ℝ) :=
  f.zeta/(f.x*f.b)*(1+f.B*e-f.xi*(1+e-mass f e))-(1-f.xi)*Γ/f.b
  -f.theta*((1-f.B)/f.b)^2*f.c*(e-f.pi e)/(1-f.c)

namespace Window
variable (p : Window z f e)
include p

theorem angle_id : 1-f.theta = f.R*(f.B-f.x*f.theta) := by
  have t := (mul_le_of_le_one_right p.g.x0.le p.Rmax).trans_lt p.g.x1
  have h := (eq_div_iff (sub_pos.mpr t).ne').mp p.eqθ
  linarith only [h]

theorem mass_id : f.b*ratio f*(1-e) = mass f e := by
  rw [ratio,mul_div_cancel₀ _ p.g.b0.ne',mass]

theorem lead_id : principal (ratio f) f.R e =
    (ratio f)^2*(e+f.b*f.R*(1-e))-1-ratio f*e := by
  have h := p.inverse
  rw [principal,div_eq_mul_one_div,h]
  ring

theorem main_id :
    f.d*ratio f*((1-f.B)/f.b-f.theta*ratio f*(1-e)) =
      (ratio f)^2*(e+f.b*f.R*(1-e))+
      f.x*(-f.y*(ratio f)^2*(e+f.b*f.R*(1-e))-f.d*(ratio f)^2*f.R*f.theta*(1-e))
      -excessB f*(f.d*ratio f*(1-f.R*mass f e)) := by
  have b := p.g.b0
  have h : f.B = f.b+f.b*excessB f := by
    rw [excessB,mul_div_cancel₀ _ b.ne']
    ring
  have u := p.angle_id
  conv at u => rhs; rw [h]
  rw [excess_eq,← p.mass_id]
  have l := congrArg (fun w => f.d*(ratio f)^2*(1-e)*w) u
  have k := congrArg (fun w => (ratio f)^2*(e+f.b*f.R*(1-e))*w) p.eqd
  linarith only [l,k]

theorem offset_id : 1+ratio f*e-f.q e =
    f.x*(ratio f*e/f.F)-excessB f*(1-e*f.d/f.F) := by
  rw [p.q_eq]
  have n := p.g.F
  field_simp
  rw [← p.norm_id]
  ring

theorem core_id : core f e = principal (ratio f) f.R e+f.x*chargePart f e := by
  rw [core,p.main_id,p.lead_id,chargePart,p.g.xi]
  have t : f.x*(excessB f/f.x) = excessB f := mul_div_cancel₀ _ p.g.x0.ne'
  conv_rhs => rw [mul_add f.x,mul_add f.x,mul_sub f.x,← mul_assoc f.x (excessB f/f.x),t]
  linarith only [p.offset_id]

theorem cancellation (Γ : ℝ) :
    gamma f e-(1-f.xi)*((1-e)*goalRate f e Γ) =
      f.b*(1-e)*(principal (ratio f) f.R e+f.x*(chargePart f e+slackPart f e Γ)) := by
  rw [mul_add f.x,← add_assoc,← p.core_id]
  have b := p.g.b0
  have x := p.g.x0
  have c := sub_pos.mpr p.g.c1
  unfold gamma goalRate core slackPart
  dsimp only [mass,bill,ratio]
  rw [p.g.xi]
  field_simp
  ring

end Window

#print axioms Window.main_id
#print axioms Window.offset_id
#print axioms Window.core_id
#print axioms Window.cancellation
end Erdos1020.Slice.LinkPrice
