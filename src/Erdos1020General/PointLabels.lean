import Erdos1020General.PointBounds

/-! The two point caps used for the power sums in the moment system. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ} {a b : ℝ}

def siteMean (r : ℕ) (f : Row n → ℝ) (i : Fin n) :=
  site r f i / ((r:ℝ)/n)

def siteScale (n r : ℕ) := (n:ℝ)/extensions n r

theorem label_formula (hr : 1 ≤ r) (hn : r < n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    let T := upperTest k r G H
    label k r G H i = inflation n r * (siteMean r T i - mean r T) / lowWeight (k+1) r := by
  have nz : 0 < n := by omega
  have pos : 0 < (r:ℝ)/n := by positivity
  dsimp only [siteMean]
  rw [site_eq hr hn,← inflate_kap hr hn,label,price,← show
    upperTest k r G H = blend r G H (upWeight k r) (lowWeight k r) from rfl]
  congr 1
  have u := inflation_pos hr hn
  have v := kap_pos_nat hr hn
  field_simp
  ring

theorem siteMean_range (p : Probability r f) (hr : 1 ≤ r) (hn : r ≤ n) (i : Fin n) :
    0 ≤ siteMean r f i ∧ siteMean r f i ≤ 1 := by
  have a : 0 < n := by omega
  have h := p.site_range hn i
  exact ⟨div_nonneg h.1 (by positivity), (div_le_iff₀ (by positivity)).mpr (by simpa using h.2)⟩

theorem Pair.siteMean_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    (upWeight k r + lowWeight k r*(1/(r:ℝ))) * mean (r-1) H * siteScale n r ≤
      siteMean r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have nz : 0 < n := by omega
  have d := extensions_pos hn.le
  have h := p.site_lower hk hr pop i
  rw [siteMean,siteScale,le_div_iff₀ (by positivity)]
  field_simp
  linarith only [h]

theorem Pair.siteMean_upper (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    siteMean r (upperTest k r G H) i ≤
      1 - lowWeight k r * (1/(r:ℝ)) * (1-mean (r-1) H) * siteScale n r := by
  have hn := (off_size hk hr pop).2.1
  have nz : 0 < n := by omega
  have d := extensions_pos hn.le
  have h := p.site_upper hk hr pop i
  rw [siteMean,siteScale,div_le_iff₀ (by positivity)]
  field_simp at h ⊢
  linarith only [h]

theorem Pair.point_caps (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    let f := inflation n r
    let B := lowWeight k r
    let mu := mean r (upperTest k r G H)
    let h := mean (r-1) H
    let b := lowWeight (k+1) r
    let a := upWeight k r;
    -(f*(mu-(a+B*(1/(r:ℝ)))*h*siteScale n r)/b) ≤ label k r G H i ∧
    label k r G H i ≤ f*(1-mu)/b-f*B*(1/(r:ℝ))*(1-h)*siteScale n r/b := by
  have hn := (off_size hk hr pop).2.1
  have d := inflation_pos (by omega) hn
  have b := low_pos (by omega : 2 ≤ k+1) hr
  dsimp only
  rw [label_formula (by omega) hn]
  constructor
  · rw [← neg_div,div_le_div_iff_of_pos_right b]
    linarith only [mul_le_mul_of_nonneg_left (p.siteMean_lower hk hr pop i) d.le]
  rw [← sub_div,div_le_div_iff_of_pos_right b]
  linarith only [mul_le_mul_of_nonneg_left (p.siteMean_upper hk hr pop i) d.le]

#print axioms label_formula
#print axioms Pair.point_caps
end Erdos1020.Slice
