import Erdos1020General.LinkPriceLower
import Erdos1020General.SectionVerdict

/-! The three upper estimates of the far argument need no threshold on
the excess. Record them without the far lower bound. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces.Pencil.Calc
attribute [local instance] reals
variable {f : Factors ℝ} {e : ℝ}
open Traces
variable {M T : Row n}

def sample (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) : Numbers :=
  let V := gapField r G H
  let U := slack m r G H
  let W := nested (r-1) H
  let J := D r V
  ⟨excess r G H,lastMean r a H,energy m r G H,higherLoss m r G H,ip r W U,ip r V U,
    ip r V (tail m r G H),ip r J J,ip r J (prod m r G H)⟩

structure Observed (n m r : ℕ) (s : Numbers) : Prop where
  p0 : 0 ≤ s.p
  d0 : 0 ≤ s.D
  j0 : 0 ≤ s.j2
  variance : lowWeight (m+1) r ^ 2 * (s.v+s.D) ≤ ceiling m r s.e
  total : s.m + upWeight m r * s.p ≤
    lowWeight (m+1) r * (s.v+xParam m^2*s.D) + meanT m r s.e * meanU n m r s.e
  high : Upper n m r s.e (meanU n m r s.e) s.m s.p s.D s.vj s.jz
  mixed : Mid n m r (densityH m r s.e) s.e (meanU n m r s.e) s.p s.D s.vj
  norm : Norm m r (densityH m r s.e) s.e s.j2 s.jz

theorem observe (p : Frame m r M T) (hm : 3 ≤ m) (ls : LSStatement m r)
    (o : OnLine (m+1) r G H) (a : Fin n) : Observed n m r (sample m r a G H) := by
  have u := square p ls o
  have j := mid p hm o
  have z := norm p o
  have t := total_limit p hm G H
  simp only [o.densities.2,o.slack_mean p.within.le,
    o.test_average p.within.le] at u j z t
  exact ⟨pay_nonneg p ls o.toPair,cost_pos p G H,nonneg _ _,variance_bound p o,t,u,j,z⟩

def ratio (f : Factors ℝ) := (1-f.b)/f.b
def excessB (f : Factors ℝ) := (f.B-f.b)/f.b
def allowance (f : Factors ℝ) (e : ℝ) := ratio f+f.x^4-f.pi e

structure Regular (f : Factors ℝ) (e : ℝ) : Prop extends Basic f where
  e0 : 0 ≤ e
  e1 : e < 1
  base : 1 ≤ f.F
  order : f.b ≤ f.B
  small : excessB f ≤ f.x^2
  saving : 0 ≤ f.pi e
  theta : 0 < f.theta
  bound : 2*f.xi ≤ 1
  c : 0 ≤ f.C

theorem variance_fee {B b e p x v D : ℝ} (hb : 0 < b) (he : e ≤ 1)
    (ho : b ≤ B) (small : (B-b)/b ≤ x^2) (hp : 0 ≤ p)
    (h : b^2 * (v+D) ≤ (b*(1-b)+(B-b)^2*e-B^2*p)*(1-e)) :
    v+D ≤ ((1-b)/b+x^4-p)*(1-e) := by
  have z := sub_nonneg.mpr ho
  have c := pow_le_pow_left₀ z ((div_le_iff₀ hb).mp small) 2
  have r := mul_le_of_le_one_right (sq_nonneg (B-b)) he
  have d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le ho 2) hp
  apply (mul_le_mul_iff_right₀ (pow_pos hb 2)).mp
  rw [← mul_assoc, mul_sub (b^2) _ p,mul_add (b^2) _ (x^4),show b^2*((1-b)/b) = b*(1-b) by field_simp]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [c,r,d]) (sub_nonneg.mpr he))

theorem Observed.ceiling {s : Numbers} (v : Observed n m r s)
    (g : Regular (actual n m r) s.e) :
    s.v+s.D ≤ allowance (actual n m r) s.e*(1-s.e) :=
  variance_fee g.b0 g.e1.le g.order g.small g.saving v.variance

theorem Observed.first {s : Numbers} (v : Observed n m r s) :
    let f := actual n m r
    s.m + (1-f.B)*s.p ≤ f.b*(s.v+f.x^2*s.D)-f.mu s.e*f.zeta*(1-s.e) := by
  intro f
  have h := v.total
  rw [slack_eq] at h
  change s.m+(1-f.B)*s.p ≤
    f.b*(s.v+f.x^2*s.D)+f.mu s.e*(-f.zeta*(1-s.e)) at h
  linarith only [h]

#print axioms observe
#print axioms variance_fee
#print axioms Observed.ceiling
#print axioms Observed.first
end Erdos1020.Slice.LinkPrice
