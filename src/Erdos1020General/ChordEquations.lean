import Erdos1020General.ChordObstruction

/-! Densities on the real equality line. This supplies the lower
endpoint of e for actual maximizers and for trimmed violations. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def excess (r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  mean r (ind G) - mean (r-1) H

def eMin (k r : ℕ) := (1/(r:ℝ)) * (1-target k r)

theorem target_eq (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    target k r = 1 - (ChordCut.avoidance n k (r-1) : ℝ) := by
  have room := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have pos : (0 : ℝ) < n.choose (r-1) := by
    exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
  rw [target,← pop,Twin.star,Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _)),
    sub_div,div_self pos.ne']
  simp [ChordCut.avoidance]

theorem target_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < target k r := by
  rw [target_eq hk hr rfl]
  exact sub_pos.mpr (by exact_mod_cast ChordCut.strict_lower hk hr rfl)

theorem up_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < upWeight k r := by
  rw [up_eq hk hr]
  exact div_pos (target_pos hk hr) (add_pos (target_pos hk hr) (failure_pos hk hr))

theorem weight_sum (k r : ℕ) : upWeight k r + lowWeight k r = 1 := sub_add_cancel _ _

theorem failure_ratio (hk : 2 ≤ k) (hr : 2 ≤ r) :
    1 - target k r - failure k r = eMin k r := by
  have ratio := ChordCut.ratios hk hr rfl
  have eq : (r:ℝ) * failure k r = ((r:ℝ)-1) * (ChordCut.avoidance (k*r-1) k (r-1) : ℝ) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) ratio
    simpa [failure,ChordCut.avoidance] using h
  have pos : (0:ℝ) < r := by positivity
  rw [eMin,target_eq hk hr rfl,sub_sub_cancel]
  field_simp
  linarith only [eq]

theorem star_line (hk : 2 ≤ k) (hr : 2 ≤ r) :
    1 - failure k r = upWeight k r + lowWeight k r * eMin k r := by
  have pos := add_pos (target_pos hk hr) (failure_pos hk hr)
  rw [← failure_ratio hk hr,upWeight,lowWeight]
  field_simp
  ring

theorem OnLine.densities (p : OnLine k r G H) :
    mean r (ind G) = upWeight k r + lowWeight k r * excess r G H ∧
    mean (r-1) H = upWeight k r * (1-excess r G H) := by
  have eq := p.balance
  unfold Score upWeight at eq
  unfold excess upWeight
  constructor
  · linear_combination eq
  linear_combination eq

theorem OnLine.edge (p : OnLine k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = k*r-1) : eMin k r ≤ excess r G H := by
  have room := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have pos : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos room
  have h : 1 - failure k r ≤ mean r (ind G) := by
    rw [failure,← pop,one_sub_div pos.ne',mean,← density_mean p.uniform,density,
      ← Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast p.at_star hk hr pop) pos.le
  rw [star_line hk hr,p.densities.1] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) (low_pos hk hr)

theorem Obstruction.nontrivial (p : Obstruction k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    excess r G H < 1 ∧ 0 < mean (r-1) H := by
  have h := p.miss
  rw [p.densities.1,upWeight] at h
  have e : excess r G H < 1 := lt_of_mul_lt_mul_left
    (by linarith only [h] : lowWeight k r * excess r G H < lowWeight k r * 1) (low_pos hk hr).le
  rw [p.densities.2]
  exact ⟨e,mul_pos (up_pos hk hr) (sub_pos.mpr e)⟩

#print axioms star_line
#print axioms OnLine.edge
#print axioms Obstruction.nontrivial
end Erdos1020.Slice
