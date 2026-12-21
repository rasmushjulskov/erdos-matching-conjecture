import Erdos1020General.MarkOrdered

/-! Uniform endpoints over a closed interval of excess values. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {a b e : ℝ}

def siteSlope (n m r : ℕ) :=
  (upWeight m r+lowWeight m r*(1/(r:ℝ)))*upWeight (m+1) r*siteScale n r

def negCap (n m r : ℕ) (b : ℝ) :=
  inflation n r*(upWeight m r+
    (lowWeight m r-lowWeight (m+1) r-siteSlope n m r)*(1-b))/lowWeight (m+1) r

def posCap (n m r : ℕ) (a b : ℝ) :=
  inflation n r*(1-upWeight m r-(lowWeight m r-lowWeight (m+1) r)*(1-b))/lowWeight (m+1) r -
    inflation n r*lowWeight m r*(1/(r:ℝ))*(1-upWeight (m+1) r*(1-a))*siteScale n r /
      lowWeight (m+1) r

theorem weight_change (hm : 2 ≤ m) (hr : 2 ≤ r) :
    0 ≤ lowWeight m r-lowWeight (m+1) r :=
  le_trans (by positivity) (Weights.delta hm hr)

theorem weight_half (hm : 2 ≤ m) (hr : 2 ≤ r) : lowWeight m r ≤ 1/2 := by
  induction m,hm using Nat.le_induction with
  | base => exact (Weights.two_eq hr).le
  | succ k h ih => exact (sub_nonneg.mp (weight_change h hr)).trans ih

theorem slope_lower (hm : 2 ≤ m) (hr : 2 ≤ r) (hn : r ≤ n) :
    lowWeight m r-lowWeight (m+1) r ≤ siteSlope n m r := by
  have b : 2 ≤ m+1 := by omega
  have h : 1 ≤ siteScale n r := by
    rw [siteScale,le_div_iff₀ (extensions_pos hn),one_mul,extensions]
    linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  have u : 1/2 ≤ upWeight m r+lowWeight m r*(1/(r:ℝ)) := by
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (low_pos hm hr).le (by positivity))
    rw [upWeight]
    linarith only [weight_half hm hr]
  have v : 1/2 ≤ upWeight (m+1) r := by
    rw [upWeight]
    linarith only [weight_half b hr]
  have p := mul_le_mul u v (by norm_num) (le_trans (by norm_num) u)
  have f := mul_le_mul p h zero_le_one (le_trans (by norm_num) p)
  unfold siteSlope
  linarith only [f,weight_half hm hr,Weights.third b hr]

theorem neg_increasing (hm : 2 ≤ m) (hr : 2 ≤ r) (hn : r < n) (le : e ≤ b) :
    negCap n m r e ≤ negCap n m r b := by
  have h := slope_lower hm hr hn.le
  unfold negCap
  apply div_le_div_of_nonneg_right _ (low_pos (by omega) hr).le
  apply mul_le_mul_of_nonneg_left _ (inflation_pos (by omega) hn).le
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr le)]

theorem pos_increasing (hm : 2 ≤ m) (hr : 2 ≤ r) (hn : r < n) (lo : a ≤ e) (hi : e ≤ b) :
    posCap n m r e e ≤ posCap n m r a b := by
  have u := up_pos (by omega : 2 ≤ m+1) hr
  have v := low_pos (by omega : 2 ≤ m+1) hr
  have z := (inflation_pos (by omega) hn).le
  have t := (low_pos hm hr).le
  have p : 0 ≤ siteScale n r := div_nonneg (Nat.cast_nonneg _) (extensions_pos hn.le).le
  unfold posCap
  refine sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ z) v.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) p) v.le)
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hi _) (weight_change hm hr)) _
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left lo _) u.le) _

theorem Frame.region_caps (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (lo : a ≤ excess r G H) (hi : excess r G H ≤ b) (i : Fin n) :
    -negCap n m r b ≤ label m r G H i ∧ label m r G H i ≤ pointCap m r G H ∧
    pointCap m r G H ≤ posCap n m r a b := by
  have hr := p.hr
  have v : 2 ≤ r := by omega
  have hn := (off_size p.hm v p.ground).2.1
  have e := o.point_caps p.hm v p.ground i
  dsimp only at e
  refine ⟨le_trans (neg_le_neg (neg_increasing p.hm v hn hi)) (le_trans (le_of_eq ?_) e.1),
    e.2,le_trans (le_of_eq ?_) (pos_increasing p.hm v hn lo hi)⟩
  · rw [o.test_average hn.le,o.densities.2,negCap,siteSlope]
    ring
  rw [pointCap,o.test_average hn.le,o.densities.2,posCap]
  ring

#print axioms weight_half
#print axioms slope_lower
#print axioms Frame.region_caps
end Erdos1020.Slice.Traces
