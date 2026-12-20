import Erdos1020General.ChordEnergy

/-! The two nontrivial spectral scales after removing the
constant and linear parts. These bounds include the four-row step. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ}

def xParam (k : ℕ) := 1/(k:ℝ)

theorem x_pos (hk : 2 ≤ k) : 0 < xParam k := by unfold xParam; positivity

theorem x_half (hk : 2 ≤ k) : xParam k ≤ 1/2 := by
  have b : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold xParam
  exact one_div_le_one_div_of_le (by norm_num) b

theorem lo_bound (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    lo r (n-r) ≤ xParam k := by
  have cap := (off_size hk (by omega) pop).1
  have room : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < (k:ℝ)*r-2 := sub_pos.mpr (by exact_mod_cast (show 2 < k*r by omega))
  rw [lo,cap,Nat.sub_sub,Nat.cast_sub (by omega : 2 ≤ k*r),
    Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,Nat.cast_ofNat,xParam]
  rw [div_le_div_iff₀ pos (by positivity)]
  linarith

theorem hi_bound (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    hi r (n-r) ≤ xParam k ^ 2 := by
  have cap := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).1
  have room : 3*r ≤ k*r := Nat.mul_le_mul_right r hk
  rw [hi,sq]
  refine mul_le_mul (lo_bound (by omega) hr pop) ?_ (by positivity) (x_pos (by omega)).le
  have kp : (3:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < (k:ℝ)*r-3 := sub_pos.mpr (by exact_mod_cast (show 3 < k*r by omega))
  rw [cap,Nat.sub_sub,Nat.cast_sub (by omega : 3 ≤ k*r),Nat.cast_mul,
    Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat,Nat.cast_ofNat,xParam]
  rw [div_le_div_iff₀ pos (by positivity)]
  linarith

theorem second_bound (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    rate n r * lo r (n-r) ≤ xParam k ^ 2 := by
  have cap := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).1
  have room : 3*r ≤ k*r := Nat.mul_le_mul_right r hk
  have kp : (3:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < (k:ℝ)*r-2 := sub_pos.mpr (by exact_mod_cast (show 2 < k*r by omega))
  have pos' : (0:ℝ) < (k:ℝ)*r-1 := by linarith
  rw [rate,lo,cap,Nat.sub_sub,Nat.cast_sub (by omega : 2 ≤ k*r),
    Nat.cast_sub (by omega : 1 ≤ k*r),Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one,Nat.cast_ofNat,xParam]
  rw [div_mul_div_comm,div_pow,div_le_div_iff₀ (mul_pos pos' pos) (by positivity)]
  linarith only [mul_nonneg (show (0:ℝ) ≤ (k:ℝ)*r by positivity) (sub_nonneg.mpr kp)]

theorem rates (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    0 ≤ lo r (n-r) ∧ lo r (n-r) ≤ xParam k ∧ 0 ≤ hi r (n-r) ∧ hi r (n-r) ≤ xParam k^2 ∧
    rate n r * lo r (n-r) ≤ xParam k ^ 2 :=
  ⟨lo_nonneg _ _,lo_bound (by omega) hr pop,hi_nonneg _ _,hi_bound hk hr pop,
    second_bound hk hr pop⟩

#print axioms rates
end Erdos1020.Slice
