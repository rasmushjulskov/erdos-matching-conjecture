import Erdos1020General.PeakDistribute

/-! Combining the two section bills cancels the conditional linear correlation. The entire off-row correction is retained. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

private theorem combine {r c ρ s u p z L A B k : ℝ} (rh : 0 ≤ r) (rr : r ≤ 1) (ch : 0 ≤ c)
    (ph : 0 ≤ ρ) (sh : 0 ≤ s) (uh : 0 ≤ u) (pf : 0 ≤ p)
    (f : A = (1+ρ)*(L-ρ*s*(z-p))-ρ*B)
    (g : (1+c)*B-u*p ≤ k)
    (h : (1+c)*(r*A)-u*((1+ρ)*z-ρ*p) ≤ k) :
    (1+ρ)*(r*(1+c)*(L-ρ*s*z)-u*z) ≤ (1+r*ρ)*k := by
  have v := mul_le_mul_of_nonneg_left g (mul_nonneg rh ph)
  have w : 0 ≤ ρ*p*((1-r)*u + r*(1+c)*(1+ρ)*s) :=
    mul_nonneg (mul_nonneg ph pf)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr rr) uh) (by positivity))
  rw [f] at h
  linarith only [v,w,h]

def bracket (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  Ordered.Sections.R r * (1+lo r (n-r)) *
    (response m r G H - rate n r*shift m r G H a*absent m r G H) -
    center m r a G H * absent m r G H

theorem lower_full (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n)
    (s : 0 ≤ shift m r G H a) (h : 0 ≤ center m r a G H) :
    (1+rate n r)*bracket m r a G H ≤
      (1+Ordered.Sections.R r * rate n r)*(need m r a G H + noise m r a G H) := by
  have hr := p.hr
  have e := off_bill p o a
  rw [fraction_off p o a] at e
  have rr : Ordered.Sections.R r ≤ 1 := by rw [R_eq hr]; exact sub_le_self _ (by positivity)
  exact combine (by unfold Ordered.Sections.R; positivity) rr (lo_nonneg ..)
    (rate_pos (by omega) p.within).le s h
    (failure_nn a r (by omega) p.within.le (fun X => (ind_range G X).2))
    (joint_response p o a) (through_bill p o a) e

theorem lower (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n)
    (s : 0 ≤ shift m r G H a) (h : 0 ≤ center m r a G H) :
    bracket m r a G H - noise m r a G H ≤ need m r a G H := by
  have hr := p.hr
  have hp := rate_pos (by omega) p.within
  have n0 := need_nn m r a G H
  have n1 : 0 ≤ noise m r a G H := by unfold noise; positivity
  have rr : Ordered.Sections.R r ≤ 1 := by rw [R_eq hr]; exact sub_le_self _ (by positivity)
  rw [sub_le_iff_le_add]
  exact le_of_mul_le_mul_left ((lower_full p o a s h).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_of_le_one_left hp.le rr)) (add_nonneg n0 n1))) (by positivity)

#print axioms lower_full
#print axioms lower
end Erdos1020.Slice.Traces.Peak
