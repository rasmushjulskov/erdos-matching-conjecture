import Erdos1020General.FirstCoarse

/-! No fourth moment estimate is needed outside the corner where
both m and r are at least 24. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem weight_quarter (hk : 2 ≤ k) (hr : 2 ≤ r) : 1/4 ≤ failure k r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have a : (2:ℝ) ≤ r := by exact_mod_cast hr
  have b : 1/((r:ℝ)-1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h : 1/failure (k+1) r ≤ 4 := (Weights.inv_D_upper (by omega) hr).trans (by linarith)
  rw [div_le_iff₀ (failure_pos hk hr)] at h
  linarith only [h]

theorem star_quarter (hk : 2 ≤ k) (hr : 2 ≤ r) : 1/4 ≤ 1-target k r := by
  have a := failure_ratio hk hr
  have z : 0 ≤ eMin k r := by
    rw [eMin,target_eq hk hr rfl,sub_sub_cancel,ChordCut.avoidance]
    positivity
  linarith only [a,z,weight_quarter hk hr]

theorem energy_nonneg (hr : 1 ≤ r) (hn : r < n) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    0 ≤ energy k r G H :=
  mul_nonneg (kap_pos_nat hr hn).le (sum_nonneg fun _ _ => sq_nonneg _)

theorem OnLine.min_rate (p : OnLine k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = k*r-1) : 1/(r:ℝ) * (1/4) ≤ excess r G H :=
  (mul_le_mul_of_nonneg_left (star_quarter hk hr) (by positivity)).trans (p.edge hk hr pop)

theorem Obstruction.energy_pos (p : Obstruction (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) : 0 < energy k r G H := by
  have e := p.min_rate (by omega) (by omega) pop
  have u := p.coarse hk hr pop ls
  have pos := x_pos (by omega : 2 ≤ k)
  exact pos_of_mul_pos_right (by linarith only [u,e,pos,show 0 < 1/(r:ℝ) by positivity] :
    0 < lowWeight (k+1) r^2 * energy k r G H) (sq_nonneg _)

theorem Obstruction.strip (p : Obstruction (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : k ≤ 23 ∨ r ≤ 23) :
    1/1000 < energy k r G H := by
  have lo := p.min_rate (by omega) (by omega) pop
  have u := p.coarse hk hr pop ls
  have v := p.energy_pos hk hr pop ls
  have b2 : lowWeight (k+1) r ^ 2 ≤ 1/4 :=
    (pow_le_pow_left₀ (low_pos (by omega) (by omega)).le
      (Weights.upper (by omega) (by omega)) 2).trans (by norm_num)
  have z := u.trans (mul_le_mul_of_nonneg_right b2 v.le)
  rcases small with sk | sr
  · have x : (1:ℝ)/23 ≤ xParam k := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast sk)
    linarith only [lo,x,z,show (0:ℝ) ≤ 1/r by positivity]
  have y : (1:ℝ)/23 ≤ 1/r := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast sr)
  linarith only [lo,y,z,x_pos (by omega : 2 ≤ k)]

def CornerInput : Prop :=
  ∀ k r : ℕ, 24 ≤ k → 24 ≤ r → LSStatement k r →
    ∀ (G : Family ((k+1)*r-1)) (H : Row ((k+1)*r-1) → ℝ),
      Obstruction (k+1) r G H → 1/16 < energy k r G H

theorem by_corner (corner : CornerInput) : EnergyInput := by
  intro k r hk hr s G H p _
  have small := (s (by omega)).1
  unfold floorV
  split
  · exact (corner k r (by omega) (by omega) small G H p).le
  exact (p.strip hk hr rfl small (by omega)).le

#print axioms weight_quarter
#print axioms Obstruction.energy_pos
#print axioms Obstruction.strip
#print axioms by_corner
end Erdos1020.Slice
