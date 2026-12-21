import Erdos1020General.TailRange

/-! Retain the negative mean of U in the total slack bound. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def supportMass (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ip r (nested (r-1) H) (slack k r G H)

theorem Pair.mass_le (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    lowWeight (k+1) r * supportMass k r G H ≤ totalSlack k r G H := by
  rw [totalSlack,split_pair]
  have u := p.gap_slack (by omega) (by omega) pop ls
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (up_nonneg (by omega) (by omega)) u)) (low_pos (by omega) (by omega)).le

theorem OnLine.mean_cost (p : OnLine (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) :
    lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(loss k r (excess r G H) * (1-excess r G H)) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have pr := rate_pos t hn
  have eq : lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(mean r (upperTest k r G H) / rate n r) *
        (lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [eq,div_rate a t pop,p.test_average hn.le,loss]
  ring

theorem Obstruction.mean_sign (p : Obstruction (k+1) r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) : avgSlack k r G H ≤ 0 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have s := rate_pos (by omega : 2 ≤ r) hn
  have d := Weights.delta (by omega : 2 ≤ k) (by omega : 2 ≤ r)
  have a := (p.nontrivial (by omega) (by omega)).1
  rw [p.slack_mean hn.le]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ((by positivity : 0 ≤ 1/(6*(k:ℝ)*(k+1))).trans d))
    (sub_nonneg.mpr a.le)) (mul_pos s b).le

theorem Obstruction.mass_bound (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    supportMass k r G H ≤ 377/1000*energy k r G H - 227/1000*xParam k := by
  have v := p.energy_pos (by omega) (by omega) pop ls
  have e := (p.small_rates hk hr pop ls small).2.2.1
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have lt := (p.nontrivial (by omega) (by omega)).1
  have w := (corner_weights hk hr).2
  have b := w.1.trans w.2
  have pos := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have u := (p.mass_le (by omega) (by omega) pop ls).trans
    (p.sandwich (by omega) (by omega) pop ls).2
  rw [p.mean_cost (by omega) (by omega) pop] at u
  have g := mul_le_mul (corner_loss hk hr lt.le)
    (by linarith : 39/40 ≤ 1-excess r G H) (by norm_num)
    ((by positivity : 0 ≤ 199/2000*xParam k).trans (corner_loss hk hr lt.le))
  have x : xParam k * xParam k ≤ (1/24)*xParam k :=
    mul_le_mul_of_nonneg_right (inv24 hk) xp
  apply le_of_mul_le_mul_left _ pos
  linarith only [u,g,x,xp,mul_le_mul_of_nonneg_right b xp,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b pos.le) v.le]

#print axioms Pair.mass_le
#print axioms Obstruction.mean_sign
#print axioms Obstruction.mass_bound
end Erdos1020.Slice
