import Erdos1020General.OppositeSpectrum

/-! The two-element coefficient for the off-row slack. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H f : Row n → ℝ}

theorem away (p : Probability r f) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    (1-rate n r/2)*mean r f*(1-mean r f) ≤ mean r f - ip r (K r univ f) f := by
  obtain ⟨pn,le⟩ := linear_size (by omega : 1 ≤ r) (by omega : r < n) f
  have b := projected_fin hr (by omega : 2*r ≤ n) f
  have l := mul_le_mul_of_nonneg_right (three_rates hr pop).1 (sub_nonneg.mpr le)
  have w : -(mean r f*(1-mean r f))/2 ≤ ip r (D r f) f := by
    linarith only [b.1,l,pn,p.variance_bound]
  have z := mul_le_mul_of_nonneg_left w (rate_pos (by omega) (by omega : r < n)).le
  rw [D_pair (by omega) (by omega)] at z
  linarith only [z]

theorem smaller_coeff (hr : 2 ≤ r) (pop : n = 3*r-1) :
    alpha n 2 r * upWeight 2 r * (1-rate n r/2) = (3-2*(1/(r:ℝ)))/8 := by
  have e := div_rate (k := 2) le_rfl hr pop 1
  have u := rate_pos hr (by omega : r < n)
  have a : alpha n 2 r * upWeight 2 r * (1-rate n r/2) = (1/rate n r)/4-1/8 := by
    rw [alpha,upWeight,Weights.two_eq hr]
    norm_num [xParam]
    field_simp
    ring
  rw [a,e]
  norm_num
  ring

theorem lower_total (p : Pair 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    (3-2*(1/(r:ℝ)))/8 * excess r G H * (1-excess r G H) ≤ totalSlack 2 r G H := by
  have h : 2 ≤ r := by omega
  have ls := LS3Hall.ls_two r (by omega)
  have hn : r < n := by omega
  rw [← smaller_coeff h pop,← gap_mean hn.le,mul_assoc,mul_assoc]
  have w := mul_le_mul_of_nonneg_left (away (p.gap_prob (by omega)) hr pop)
    (mul_pos (alpha_range (k := 2) le_rfl h hn).1 (up_pos le_rfl h)).le
  exact le_trans (by linarith only [w]) (p.mixed_alpha (k := 2) le_rfl h pop ls)

def Pay (b y e : ℝ) :=
  let d := 1/2-b
  let mu := 1/2+d*(1-e)
  (1-e)*((3-2*y)/8*e+(2-y)*mu*d)

theorem lower_pair (p : OnLine 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    let T := upperTest 2 r G H
    Pay (lowWeight 3 r) (1/(r:ℝ)) (excess r G H) ≤ ip r (D r T) T := by
  have h : 2 ≤ r := by omega
  have hn : r < n := by omega
  have pb := low_pos (k := 3) (by decide) h
  have pr := rate_pos h hn
  have a := lower_total p.toPair hr pop
  have eq : lowWeight 3 r * mean r (upperTest 2 r G H) * avgSlack 2 r G H =
      -(mean r (upperTest 2 r G H) / rate n r) *
        (lowWeight 2 r - lowWeight 3 r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [total_decomposition (k := 2) le_rfl h hn,eq,div_rate (k := 2) le_rfl h pop,
    p.test_average hn.le,upWeight,Weights.two_eq h] at a
  norm_num only [Nat.cast_ofNat] at a
  dsimp only [Pay]
  linarith only [a]

theorem pay_tests (p : OnLine 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    let e := excess r G H
    let V := varLimit n 2 r e (mean (r-1) H)
    let w := Pay (lowWeight 3 r) (1/(r:ℝ)) e
    w ≤ V ∧ w ≤ lowWeight 3 r ^ 2 * energy 2 r G H + V/4 := by
  have h : 2 ≤ r := by omega
  have hn : r < n := by omega
  have b := p.test_variance (by omega) hn.le
  obtain ⟨l,u,_⟩ := higher (p.blend_prob h 2 le_rfl) hr pop
  rw [scaled_energy (k := 2) le_rfl h hn] at u
  have a := lower_pair p hr pop
  exact ⟨a.trans (l.trans b),a.trans (u.trans (add_le_add_right
    (div_le_div_of_nonneg_right b (show (0:ℝ) ≤ 4 by norm_num)) _))⟩

#print axioms lower_total
#print axioms pay_tests
end Erdos1020.Slice.Ordered
