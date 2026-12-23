import Erdos1020General.PeakLower
import Erdos1020General.SectionMidterm

/-! Optimize the one-sided spectral bound without assuming that either quadratic coefficient is strictly positive. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem envelope {z d c a : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (test : ∀ t : ℝ, 0 ≤ t → 2*t*z ≤ t^2*a + c^2*d) :
    z ≤ c*Real.sqrt (a*d) := by
  by_cases u : z ≤ 0
  · exact u.trans (by positivity)
  have hz := lt_of_not_ge u
  have ha : 0 < a := by
    by_contra! h
    let s := (c^2*d+1)/z
    have e : 0 ≤ s := by unfold s; positivity
    have w : s*z = c^2*d+1 := div_mul_cancel₀ _ hz.ne'
    linarith only [w,test s e,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h,
      mul_nonneg (sq_nonneg c) hd]
  have e := test (z/a) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ha.le hd)]
  field_simp at e
  linarith only [e]

def zeta (n m r : ℕ) := premium m r / rate n r
def saved (m r : ℕ) (H : Row n → ℝ) := saving m r (mean (r-1) H)
def risk (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  Real.sqrt ((1-excess r G H)*(excess r G H - saved m r H)*higherLoss m r G H)

theorem reward_eq (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    avgSlack m r G H = -zeta n m r * (1-excess r G H) := by
  have hr := p.hr
  have b := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have h := rate_pos (by omega) p.within
  rw [avgSlack,o.test_average p.within.le,zeta,premium]
  field_simp
  ring

theorem middle_bound (p : Frame m r M T) (hm : 3 ≤ m) (o : OnLine (m+1) r G H) :
    let b := lowWeight (m+1) r
    let B := lowWeight m r
    let V := gapField r G H
    let e := excess r G H
    let P := ip r V (slack m r G H)
    let c := c₁ n m r
    b*(1+c)*ip r V (tail m r G H) +
      c*(B*(1-e)*saved m r H - (B-b)*e*(1-e)-b*(P-e*avgSlack m r G H)) ≤
        c₂ n m r * b * risk m r G H := by
  have hr := p.hr
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have k : 0 ≤ c₂ n m r := div_nonneg
    (mul_nonneg (lo_nonneg ..) (add_nonneg zero_le_one (x_pos p.hm).le)) (by norm_num)
  have v := mid p hm o
  dsimp only [Mid] at v
  dsimp only [risk,saved]
  refine envelope (cost_pos p G H) (mul_nonneg k b.le) ?_
  intro t ht
  rw [mul_pow, mul_assoc (c₂ n m r ^ 2)]
  exact v t ht

#print axioms envelope
#print axioms reward_eq
#print axioms middle_bound
end Erdos1020.Slice.Traces.Peak
