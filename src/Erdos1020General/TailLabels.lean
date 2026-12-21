import Erdos1020General.PointLabels

/-! A uniform absolute bound on the individual coefficients when
both parameters are large and v ≤ 1/16. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem OnLine.mean_interval (p : OnLine (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (hn : r ≤ n) :
    upWeight k r ≤ mean r (upperTest k r G H) ∧
    mean r (upperTest k r G H) ≤ upWeight (k+1) r := by
  have a := (p.gap_prob (by omega)).mean_range
  rw [gap_mean hn] at a
  have b : 0 ≤ lowWeight k r - lowWeight (k+1) r :=
    le_trans (by positivity) (Weights.delta (by omega) (by omega))
  rw [p.test_average hn]
  exact ⟨le_add_of_nonneg_right (mul_nonneg b (sub_nonneg.mpr a.2)),
    by unfold upWeight; linarith only [mul_nonneg b a.1]⟩

theorem Obstruction.small_labels (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) (i : Fin n) : |label k r G H i| ≤ 209/200 := by
  have s : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size s t pop).2.1
  have nz : 0 < n := by omega
  obtain ⟨bl,_,bu⟩ := corner_weights hk hr
  have h := (p.small_rates hk hr pop ls small).2.2.2
  have siteMin : upWeight k r * mean (r-1) H ≤ siteMean r (upperTest k r G H) i := by
    rw [siteMean,le_div_iff₀ (by positivity),mul_comm]
    exact p.site_min s t pop i
  have lower : (623/1000)*(607/1000) ≤ siteMean r (upperTest k r G H) i :=
    le_trans (mul_le_mul (by unfold upWeight; linarith only [bu] : 623/1000 ≤ upWeight k r)
      h (by norm_num) (up_nonneg s t)) siteMin
  have cap := (siteMean_range (p.blend_prob t k s) (by omega : 1 ≤ r) hn.le i).2
  obtain ⟨mu,ma⟩ := p.mean_interval (by omega) (by omega) hn.le
  unfold upWeight at mu ma
  have b := low_pos (by omega : 2 ≤ k+1) t
  have f := inflation_pos (by omega) hn
  have g := corner_inflation hk hr pop
  have d := Weights.delta_cap (by omega : 4 ≤ k) t
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv24 hk) 2) b.le
  rw [label_formula (by omega) hn,abs_le,le_div_iff₀ b,div_le_iff₀ b]
  constructor
  · have e : mean r (upperTest k r G H) - siteMean r (upperTest k r G H) i ≤ 3/10 :=
      by linarith only [ma,bl,lower]
    linarith only [bl,mul_le_mul e g f.le (by norm_num)]
  have l : siteMean r (upperTest k r G H) i - mean r (upperTest k r G H) ≤
      (1+(1/24)^2)*lowWeight (k+1) r := by linarith only [cap,mu,d,u]
  linarith only [mul_le_mul l g f.le (by positivity),b]

theorem Obstruction.deleted_bound (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    JointAvg r (fun X Y => diff (label k r G H) X Y ^ 2) ≤ 3/1000 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have f := inflation_pos (by omega) hn
  have v := p.energy_pos (by omega) (by omega) pop ls
  rw [deleted_square (by omega) hn]
  refine le_trans (mul_le_mul (mul_le_mul (inv24 hr) (corner_inflation hk hr pop)
    f.le (by norm_num)) small v.le (by norm_num)) ?_
  norm_num

#print axioms Obstruction.small_labels
#print axioms Obstruction.deleted_bound
end Erdos1020.Slice
