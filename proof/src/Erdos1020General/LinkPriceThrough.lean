import Erdos1020General.LinkPriceNested
import Erdos1020General.LinkPriceLower

/-! Express both last-section charges in terms of the standard scalar
parameters and the conditional mean of the upper test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}
open Traces.Pencil.Calc
attribute [local instance] reals

def qMax (f : Factors ℝ) (e t : ℝ) :=
  ((1-f.B)*e + f.R*(f.B*f.F-f.x)*(mass f e-t))/f.b

def deficit (f : Factors ℝ) (e t : ℝ) :=
  (1-f.B*f.R)*(f.B*f.R)*f.F*(mass f e-t)

def chiMax (f : Factors ℝ) (e t q : ℝ) :=
  let v := f.mu e/f.b-q
  (1+f.rho)*q^2+v*(1/f.b-v)-deficit f e t/f.b^2

theorem scaled_mean (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    let f := actual n m r
    mean r (scaled m r G H) = f.mu (excess r G H)/f.b := by
  have e : mean r (scaled m r G H) =
      (lowWeight (m+1) r)⁻¹ * mean r (upperTest m r G H) := by
    unfold mean scaled
    rw [avg_mul_left]
  rw [e,o.test_average p.within.le,inv_mul_eq_div]
  rfl

theorem scaled_last (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    let f := actual n m r
    let D := layer (r-1) (ground a)
    let e := excess r G H
    avg D (part a (upperTest m r G H)) = f.mu e - f.b*lost m r a G H := by
  have hr := p.hr
  have b := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have f := on_average p a G H
  rw [scaled_mean p o] at f
  have g : (lowWeight (m+1) r)⁻¹ *
      avg (layer (r-1) (ground a)) (part a (upperTest m r G H)) =
      (actual n m r).mu (excess r G H) / lowWeight (m+1) r + Peak.shift m r G H a := by
    rw [← avg_mul_left]; exact f
  rw [inv_mul_eq_div,div_eq_iff b.ne',add_mul,div_mul_cancel₀ _ b.ne'] at g
  dsimp only [lost]
  rw [g, mul_neg,sub_neg_eq_add,mul_comm (Peak.shift ..)]
  rfl

theorem lost_le (p : Frame m r M T) (o : OnLine (m+1) r G H) (ha : Final a) :
    lost m r a G H ≤ qMax (actual n m r) (excess r G H) (lastMean r a H) := by
  have hr := p.hr
  have b := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have h := (through_bounds p o.toPair ha).1
  have s := split_avg a p.hm (by omega) p.ground H
  rw [o.densities.2] at s
  rw [scaled_last p o,eq_sub_of_add_eq s.symm] at h
  rw [qMax,le_div_iff₀' (show 0 < (actual n m r).b from b)]
  have mu : (actual n m r).mu (excess r G H) =
      upWeight m r + (lowWeight m r - lowWeight (m+1) r)*(1-excess r G H) := rfl
  rw [mu] at h
  dsimp only [actual,upWeight,xParam,mass,Sections.factor] at h ⊢
  linarith only [h]

theorem variance_last {α : Type*} (D : Finset α) (g : α → ℝ)
    {b u t : ℝ} (hb : 0 < b) (e : avg D g = u)
    (h : t ≤ avg D (fun X => g X * (1-g X))) :
    dot D (fun X => b⁻¹*g X) (fun X => b⁻¹*g X) -
      (avg D (fun X => b⁻¹*g X))^2 ≤ u/b*(1/b-u/b)-t/b^2 := by
  have f : (fun X => b⁻¹*g X * (b⁻¹*g X)) =
      (fun X => (b⁻¹)^2*(g X*g X)) := by ext; ring
  simp only [mul_sub,mul_one,avg_sub,e,← sq] at h
  rw [dot,f,avg_mul_left,avg_mul_left,e]
  field_simp
  linarith only [h]

theorem chi_le (p : Frame m r M T) (o : OnLine (m+1) r G H) (ha : Final a) :
    chi m r a G H ≤ chiMax (actual n m r) (excess r G H) (lastMean r a H) (lost m r a G H) := by
  have hr := p.hr
  have b := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have h := (through_bounds p o.toPair ha).2
  rw [o.densities.2] at h
  have u := variance_last _ _ b (scaled_last p o a) h
  have d : (actual n m r).b = lowWeight (m+1) r := rfl
  rw [d,sub_div,mul_div_cancel_left₀ _ b.ne'] at u
  dsimp only [chi,chiMax]
  rw [add_sub_assoc,show (Peak.shift m r G H a)^2 = lost m r a G H^2 from (neg_sq _).symm]
  exact add_le_add le_rfl u

#print axioms scaled_last
#print axioms lost_le
#print axioms chi_le
end Erdos1020.Slice.LinkPrice
