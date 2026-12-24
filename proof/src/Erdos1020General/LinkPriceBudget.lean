import Erdos1020General.LinkPriceSample
import Erdos1020General.LinkPriceExtremum
import Erdos1020General.LinkPriceProductFee

/-! Sufficient scalar tests for the upper estimate. The roof and
distance tests are only needed if the roof is positive. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces.Pencil.Calc
attribute [local instance] reals
variable {f : Factors ℝ} {e : ℝ}
variable {s : Numbers} {Γ t H₀ p w : ℝ}

def goalRate (f : Factors ℝ) (e Γ : ℝ) :=
  f.b*f.q e-(1+f.B*e)*f.zeta+f.x*Γ

def credit (f : Factors ℝ) (e Γ : ℝ) :=
  f.q e-f.zeta*(1+(1+2*excessB f)*e)+f.x*Γ/f.b

theorem credit_eq (d : Basic f) (e Γ : ℝ) :
    f.b*credit f e Γ = goalRate f e Γ+f.mu e*f.zeta := by
  have b := d.b0
  change _ = _ + (1-f.B+(f.B-f.b)*(1-e))*f.zeta
  unfold credit goalRate excessB
  field_simp
  ring

structure Budget (f : Factors ℝ) (e Γ t H₀ p w : ℝ) : Prop where
  roof : allowance f e-credit f e Γ ≤ (1-f.x^2)*t
  root : 0 ≤ H₀
  cost : (e-f.pi e)*t ≤ H₀^2
  prod : 0 ≤ p
  norm : f.b*((1-f.B)/f.b)^4 ≤ 16*f.theta*(1+f.C/f.size e)*(f.q e)^2*(1-e)*p
  dist : f.x^2*t+(1-e)*f.zeta^2 ≤ 4*f.q e*f.x*w
  total : mixedBudget f e H₀+p+w ≤ Γ

theorem Observed.roof (v : Observed n m r s) (g : Regular (actual n m r) s.e)
    (b : Budget (actual n m r) s.e Γ t H₀ p w)
    (low : let f := actual n m r
           (1-s.e)*goalRate f s.e Γ < s.m+(1-f.B)*s.p) :
    s.D < (1-s.e)*t := by
  let f := actual n m r
  have u := sub_pos.mpr g.e1
  have x : 0 < 1-f.x^2 := by
    have l := mul_pos (sub_pos.mpr g.x1) (add_pos one_pos g.x0)
    change 0 < (1-f.x)*(1+f.x) at l
    linarith only [l]
  have r : credit f s.e Γ*(1-s.e) < s.v+f.x^2*s.D := by
    apply (mul_lt_mul_iff_right₀ g.b0).mp
    rw [← mul_assoc,credit_eq g.toBasic]
    linarith only [v.first,low]
  apply (mul_lt_mul_iff_right₀ x).mp
  linarith only [r,v.ceiling g,mul_le_mul_of_nonneg_right b.roof u.le]

theorem Observed.mix_fee (v : Observed n m r s) (g : Regular (actual n m r) s.e)
    (b : Budget (actual n m r) s.e Γ t H₀ p w) (h : s.D < (1-s.e)*t) :
    let f := actual n m r
    f.B*s.vj ≤ (1-s.e)*(f.x*mixedBudget f s.e H₀)+f.B*s.p := by
  intro f
  have u := sub_pos.mpr g.e1
  have c : (s.e-f.pi s.e)*s.D ≤ (1-s.e)*H₀^2 := by
    rcases le_total (s.e-f.pi s.e) 0 with l|l
    · exact (mul_nonpos_of_nonpos_of_nonneg l v.d0).trans (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h.le l,mul_le_mul_of_nonneg_left b.cost u.le]
  have m := v.mixed
  rw [slack_eq] at m
  exact mixed_budget g.toBasic (mixed_optimum g.toBasic.low g.toBasic.high g.b0 g.order
    g.saving u.le v.p0 v.d0 b.root c m)

theorem Observed.prod_fee (v : Observed n m r s) (g : Regular (actual n m r) s.e)
    (b : Budget (actual n m r) s.e Γ t H₀ p w) :
    let f := actual n m r;
    -(f.q s.e*f.charge*s.j2+f.q s.e*(1-s.e)*p) ≤ (1-f.B)/f.F*s.jz := by
  intro f
  have u := sub_pos.mpr g.e1
  have k : 0 < f.size s.e :=
    add_pos_of_pos_of_nonneg (mul_pos g.b1 u) (mul_nonneg g.c g.e0)
  have d := charge_bounds g.toBasic g.theta g.bound
  exact product_fee g.base g.b0 v.j0 (g.toBasic.q g.e0) u.le b.prod d.1.le d.2.1
    (norm_price g.b0 v.j0 g.c k (v.norm g.c k) b.norm)

#print axioms credit_eq
#print axioms Observed.roof
#print axioms Observed.mix_fee
#print axioms Observed.prod_fee
end Erdos1020.Slice.LinkPrice
