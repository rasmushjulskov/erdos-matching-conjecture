import Erdos1020General.PeakResponse
import Erdos1020General.RankPoint

/-! Pressure from the two failures versus the off-section lower bound. Both appearances of the unmarked density are kept. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n} {q : ℝ}

def ceiling (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  1+premium m r*excess r G H - (1+premium m r)*(1/(r:ℝ)) *
    Ordered.Sections.factor m r * (1-mean (r-1) H)

def offer (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  Ordered.Sections.R r * (1+lo r (n-r)) *
    (lowWeight (m+1) r * energy m r G H + lowWeight m r * adjustment m r G H -
      rate n r*shift m r G H a*absent m r G H) - center m r a G H * absent m r G H

theorem ceiling_eq (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    pointCap m r G H / inflation n r = ceiling m r G H := by
  have hr := p.hr
  have hm := p.hm
  have hp := inflation_pos (by omega) p.within
  have b := low_pos (by have := p.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have e : siteScale n r = Ordered.Sections.factor m r := by
    rw [siteScale,p.ext_eq,Low.pop_cast p]
    field_simp
  rw [pointCap,ceiling,e,premium,o.test_average p.within.le,upWeight]
  field_simp
  ring

theorem margin_nn (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    0 ≤ balance m r a G H := by
  simpa only [one_mul] using le_trans (paid p o.toPair a zero_le_one).1
    (paid p o.toPair a zero_le_one).2

theorem ceiling_le (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    shift m r G H a ≤ ceiling m r G H := by
  rw [← ceiling_eq p o]
  exact sub_nonneg.mp (margin_nn p o a)

theorem pressure (p : Frame m r M T) (hm : 3 ≤ m) (o : OnLine (m+1) r G H)
    (ls : LSStatement m r) (s : 0 ≤ shift m r G H a) (h : 0 ≤ center m r a G H)
    (hq : 0 ≤ q) (cap : quota m r a G H ≤ q * lowerPrice m r) :
    (2*Real.sqrt (upperDebit m r*q)+center m r a G H) *
      (offer m r a G H - noise m r a G H) ≤
      q*(ceiling m r G H-shift m r G H a) +
      2*penalty m r G H * Real.sqrt (q*(ceiling m r G H-shift m r G H a)) +
      (penalty m r G H)^2 := by
  have f := upper p o.toPair ls h hq ((quota_bound p o a).trans cap)
  rw [balance,ceiling_eq p o] at f
  apply le_trans _ f
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b : offer m r a G H ≤ bracket m r a G H :=
    sub_le_sub (mul_le_mul_of_nonneg_left
      (sub_le_sub (response_bound p hm o ls) le_rfl)
      (mul_nonneg (by unfold Ordered.Sections.R; positivity)
        (add_nonneg zero_le_one (lo_nonneg ..)))) le_rfl
  exact (sub_le_sub b le_rfl).trans (lower p o a s h)

#print axioms ceiling_eq
#print axioms ceiling_le
#print axioms pressure
end Erdos1020.Slice.Traces.Peak
