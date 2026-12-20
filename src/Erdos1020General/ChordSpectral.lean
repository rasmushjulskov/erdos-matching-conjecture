import Erdos1020General.ChordRates

/-! Spectral estimates used on the upper blend and its gap. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {f : Row n → ℝ}

theorem projected_fin (hr : 3 ≤ r) (hn : 2*r ≤ n) (f : Row n → ℝ) :
    let l := linearGram r f f
    Band (lo r (n-r)) (hi r (n-r)) (cov r f f - l) (ip r (D r f) f - l)
      (ip r (D r f) (D r f) - l) := by
  simpa only [Projected,Fintype.card_fin] using
    projected hr (show 2*r ≤ Fintype.card (Fin n) by simpa) f

theorem D_pair (hr : 2 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    rate n r * ip r (D r f) g = mean r f * mean r g - ip r (K r univ f) g := by
  have pos := rate_pos hr hn
  have op : D r f = fun X => (mean r f - K r univ f X) / rate n r := by
    ext X
    rw [D,Fintype.card_fin,ratio_one]; rfl
  rw [op]
  unfold ip dot mean
  rw [← avg_mul_left,← avg_mul_left,← avg_sub]
  refine avg_congr fun X _ => ?_
  field_simp

theorem Band.square_bound {a b R W Z : ℝ} (p : Band a b R W Z) (h : b ≤ a) :
    Z ≤ a^2 * R := by
  linarith only [p.2.2,mul_le_mul_of_nonpos_left p.1 (sub_nonpos.mpr h)]

theorem Probability.first_bound (p : Probability r f) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (D r f) f ≤ cov r f f ∧
    ip r (D r f) f ≤ linearGram r f f + xParam k ^ 2/4 ∧
    ip r (D r f) (D r f) ≤ linearGram r f f + xParam k ^ 2/4 := by
  have hn := (off_size (by omega) (by omega) pop).2.2
  obtain ⟨pn,le⟩ := linear_size (by omega : 1 ≤ r) (by omega) f
  have b := projected_fin hr hn f
  have h := hi_le_lo hr (show r ≤ n-r by omega)
  have hlo := lo_bound (by omega) hr pop
  have one : hi r (n-r) ≤ 1 := by linarith only [h,hlo,x_half (by omega : 2 ≤ k)]
  have nonneg := sub_nonneg.mpr le
  have upper : cov r f f - linearGram r f f ≤ 1/4 :=
    le_trans (sub_le_self _ pn) p.quarter
  have sqlo : lo r (n-r)^2 ≤ xParam k^2 := by
    nlinarith only [lo_nonneg r (n-r),hlo]
  refine ⟨?_,?_,?_⟩
  · linarith only [b.2.1,mul_le_of_le_one_left nonneg one]
  · linarith only [b.2.1,mul_le_mul (hi_bound hk hr pop) upper nonneg (sq_nonneg _)]
  linarith only [b.square_bound h,mul_le_mul sqlo upper nonneg (sq_nonneg _)]

theorem Probability.away (p : Probability r f) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    (1-xParam k ^ 2) * mean r f * (1-mean r f) ≤
      mean r f - ip r (K r univ f) f := by
  obtain ⟨_,lt,hn⟩ := off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop
  have pn := (linear_size (by omega) lt f).1
  have b := projected_fin hr hn f
  have h : -(lo r (n-r)) * cov r f f ≤ ip r (D r f) f := by
    linarith only [b.1,pn,mul_nonneg (lo_nonneg r (n-r)) pn]
  have z := mul_le_mul_of_nonneg_left h (rate_pos (by omega) lt).le
  rw [D_pair (by omega) lt] at z
  have bnd := mul_le_mul (second_bound hk hr pop) p.variance_bound
    (pn.trans (linear_size (by omega) lt f).2) (sq_nonneg _)
  linarith only [z,bnd]

#print axioms D_pair
#print axioms Probability.first_bound
#print axioms Probability.away
end Erdos1020.Slice
