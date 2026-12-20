import Erdos1020General.ChordFlux

/-! The boundary identity for the first projection. Here k denotes
the number of remaining rows after an upper row has been removed. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def FirstIdentity (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop :=
  let c := label k r G H
  let U := slack k r G H
  let x := 1/(k:ℝ)
  moment r H c U x =
    (1-x) * moment r H c U r +
    (1-x*(1/(r:ℝ))) * mean (r-1) H * variance r c +
    x * mixed k r G H H c

theorem spare_count (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    ((n-(r-1)-r:ℕ):ℝ) = ((k:ℝ)-1)*r := by
  have cap : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  rw [Nat.succ_mul] at pop
  rw [show n-(r-1)-r = k*r-r by omega,Nat.cast_sub cap,Nat.cast_mul]
  ring

theorem inverse_rate (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    1/(k:ℝ) / rate n r = 1 - 1/(k:ℝ)*(1/(r:ℝ)) := by
  have cap : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  have kp : (0:ℝ) < k := by positivity
  have rp : (0:ℝ) < r := by positivity
  rw [rate,(off_size hk hr pop).1,Nat.cast_sub (show 1 ≤ k*r by omega),Nat.cast_mul,Nat.cast_one]
  field_simp

theorem label_zero (k r : ℕ) (G : Family n) (H : Row n → ℝ) :
    ∑ i, label k r G H i = 0 := price_sum _ _ _ _ _ _

theorem deleted_first (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (G : Family n) (H : Row n → ℝ) :
    let c := label k r G H
    let U := slack k r G H
    ((k:ℝ)-1)*r * deleted r H c U =
      deleted r H c U - moment r H c U 0 +
      mean (r-1) H * (variance r c / rate n r) + mixed k r G H H c := by
  let c := label k r G H
  have hz : ∑ i, c i = 0 := label_zero k r G H
  have id := contraction (k := k) (G := G) (H := H) hr (off_size hk hr pop).2.2 c H
  rw [spare_count hk hr pop,neg_lower r H c _ hz,show lin c univ = 0 from hz,
    mul_zero,zero_sub,mul_neg,sub_neg_eq_add] at id
  simp only [variance,sq]
  exact id

theorem first_identity (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    FirstIdentity k r G H := by
  have h := deleted_first hk hr pop G H
  have kp : (0:ℝ) < k := by positivity
  unfold FirstIdentity
  dsimp only at h ⊢
  rw [moment_affine _ _ _ _ (1/(k:ℝ)),moment_affine _ _ _ _ (r:ℝ),← inverse_rate hk hr pop]
  field_simp [show rate n r ≠ 0 from (rate_pos hr (off_size hk hr pop).2.1).ne'] at h ⊢
  linarith only [h]

theorem Pair.first_lower (p : Pair (k+1) r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    let c := label k r G H
    let U := slack k r G H
    let x := 1/(k:ℝ)
    (1-x*(1/(r:ℝ))) * mean (r-1) H * variance r c +
      x * mixed k r G H H c ≤ moment r H c U x := by
  have eq := first_identity (G := G) (H := H) hk hr pop
  have pos := p.ordered hr (off_size hk hr pop).2.1 (up_nonneg hk hr)
    (low_pos hk hr).le (low_pos (by omega : 2 ≤ k+1) hr).le
  have nn := p.moment_nonneg (U := slack k r G H) (by omega : 1 ≤ r) pos
    (fun X hx => (p.localizes hk hr pop ls X hx).1)
  have cap : 0 ≤ 1 - 1/(k:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (by exact_mod_cast (show 1 ≤ k by omega)) |>.trans (by norm_num))
  dsimp only [FirstIdentity] at eq
  dsimp only
  rw [eq,add_assoc]
  exact le_add_of_nonneg_left (mul_nonneg cap nn)

#print axioms first_identity
#print axioms Pair.first_lower
end Erdos1020.Slice
