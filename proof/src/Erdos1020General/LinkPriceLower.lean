import Erdos1020General.LinkPriceRetain
import Erdos1020General.SectionCosts

/-! The lower comparison with a free last price. The charge is based on
the actual off-mean and the through expectation remains unestimated. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces.Pencil.Calc
attribute [local instance] reals

def mass (f : Factors ℝ) (e : ℝ) := (1-f.b)*(1-e)
def off (f : Factors ℝ) (e p : ℝ) := f.F*mass f e-f.x*f.R*p
def carry (f : Factors ℝ) := f.F-f.x/f.B
def muC (f : Factors ℝ) (e p : ℝ) :=
  f.d/f.b * (f.R*(f.x*(1-f.B)+(f.B-2*f.x*f.theta)*off f e p)) / carry f
def mix (f : Factors ℝ) (M P : ℝ) := (1-f.xi)*M+f.xi*(1-f.B)*P
def bill (f : Factors ℝ) (J : ℝ) := f.xi*((1-f.B)^2/f.b)*(J/(1-f.c))

def gamma (f : Factors ℝ) (e : ℝ) :=
  let h := mass f e
  f.d/f.b*((1-f.B)*h-f.theta*h^2) - f.xi*(-f.zeta*(1-e))*(h-(1-f.B)*e)
    - bill f (f.c*(1-e)*(e-f.pi e))

theorem retain_scale {x d b y u A h e M P t F J C W s p L : ℝ}
    (hy : 0 < y) (hb : 0 < b) (hf : 0 < F) (hs : 0 < s) (ed : x/y = d)
    (hx : 0 ≤ x) (ht : 0 ≤ t)
    (paid : y*(b*(M-A*P-u*(h-A*e))+A^2*J) ≤ h^2-W)
    (test : x*(F*(A*h-t*W)-C*p)+s*(y*b*L) ≤ F*(y*b*M)) :
    d/b*(A*h-t*h^2) - x*t*u*(h-A*e) + x*t*(A^2/b)*J +
      s/F*(L-p*(d/b*C/s)) ≤ (1-x*t)*M+x*t*A*P := by
  apply (mul_le_mul_iff_right₀ (mul_pos hf (mul_pos hy hb))).mp
  have eq : y*b*(d/b) = x := by rw [← ed]; field_simp
  have eq' : F*(y*b)*(s/F*(L-p*(d/b*C/s))) = s*(y*b*L)-x*C*p := by
    rw [← eq]
    field_simp
  have eq'' : F*(y*b)*(x*t*(A^2/b)*J) = F*y*x*t*A^2*J := by field_simp
  rw [mul_add _ _ (s/F*_),eq',mul_add _ _ (x*t*(A^2/b)*J),eq'',mul_sub,
    ← mul_assoc, mul_assoc F _ (d/b),eq]
  linarith only [test,mul_le_mul_of_nonneg_left paid (mul_nonneg (mul_nonneg hf.le hx) ht)]

theorem lower (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (ha : Final a) (ls : LSStatement m r) (p : OnLine (m+1) r G H)
    (guard : 2*(1/(m:ℝ))*theta m r ≤ lowWeight m r) (hs : 0 < kept m r) :
    let f := actual n m r
    let V := gapField r G H
    let U := slack m r G H
    let t := lastMean r a H
    let e := excess r G H
    bill f (ip r (D r V) (D r V)) + gamma f e +
      carry f/f.F * (LF m r a G H - t*muC f e t) ≤
      mix f (ip r (nested (r-1) H) U) (ip r V U) := by
  have hr' : 2 ≤ r := by omega
  have hn := (off_size hm hr' pop).2.1
  have l := retained_balance hm hr' pop ha ls p.toPair guard
  have pay := W_paid hm hr pop p
  dsimp only at l pay
  have w := retain_scale (rate_pos hr' hn) (low_pos (by omega : 2 ≤ m+1) hr')
    (factor_pos m r) hs (inverse_rate hm hr' pop) (x_pos hm).le (theta_pos hm hr) pay l
  have o : offMean r a H =
      Sections.factor m r*mean (r-1) H-1/(m:ℝ)*Sections.R r*lastMean r a H := by
    rw [split_avg a hm hr' pop,add_sub_cancel_right]
  have avg : avgSlack m r G H = meanU n m r (excess r G H) := p.slack_mean hn.le
  rw [o,p.densities.2,avg,slack_eq] at w
  dsimp only [gamma,bill]
  apply le_trans _ w
  apply add_le_add_left
  rw [sub_div _ _ (1-lo r (n-r)),mul_sub (1/(m:ℝ)*theta m r*(upWeight m r^2/lowWeight (m+1) r))]
  exact le_of_eq ((show ∀ x y z : ℝ, x + (y-z) = y+(x-z) from fun _ _ _ => by ring) _ _ _)

#print axioms retain_scale
#print axioms lower
end Erdos1020.Slice.LinkPrice
