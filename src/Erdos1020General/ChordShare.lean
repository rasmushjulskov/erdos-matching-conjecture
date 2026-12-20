import Erdos1020General.ChordDensity

/-! The lower coefficient is at least the fraction of all rows meeting
a given label. It suffices to union bound the two star probabilities. -/

open Finset
noncomputable section
namespace Erdos1020.Slice

variable {n k r s : ℕ}

def PointShare (k r : ℕ) := (1:ℝ) / k ≤ lowWeight k r

theorem union_count (hs : s ≤ n) (hr : 1 ≤ r) :
    Twin.star n s r ≤ s * (n-1).choose (r-1) := by
  induction s with
  | zero => simp [Twin.star]
  | succ s ih =>
    have u := ih (by omega)
    have h : (n-s).choose r =
        (n-(s+1)).choose (r-1) + (n-(s+1)).choose r := by
      simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hr,
        show n-(s+1)+1 = n-s by omega] using Nat.choose_succ_succ (n-(s+1)) (r-1)
    have le := Nat.choose_le_choose (r-1) (show n-(s+1) ≤ n-1 by omega)
    unfold Twin.star at u ⊢
    rw [Nat.succ_mul]
    omega

theorem union_prob (hs : s ≤ n) (hr : 1 ≤ r) (hn : r ≤ n) :
    (n:ℝ) * ((Twin.star n s r : ℝ) / n.choose r) ≤ (s:ℝ)*r := by
  have pos : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn
  rw [← mul_div_assoc,div_le_iff₀ pos]
  have count : n * (n-1).choose (r-1) = n.choose r * r := by
    simpa only [Nat.sub_add_cancel hr,Nat.sub_add_cancel (hr.trans hn)] using
      Nat.add_one_mul_choose_eq (n-1) (r-1)
  have he : n * Twin.star n s r ≤ s*r*n.choose r := calc
    _ ≤ n * (s * (n-1).choose (r-1)) := Nat.mul_le_mul_left n (union_count hs hr)
    _ = s * (n * (n-1).choose (r-1)) := by ac_rfl
    _ = _ := by rw [count]; ac_rfl
  exact_mod_cast he

theorem point_share (hk : 2 ≤ k) (hr : 2 ≤ r) : PointShare k r := by
  let q := k*r-1
  have nr : r ≤ q := (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have ns : k-1 ≤ q := by
    have := Nat.mul_le_mul_left k (by omega : 1 ≤ r)
    rw [Nat.mul_one] at this
    unfold q
    omega
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have pos : (0:ℝ) < q.choose r := by exact_mod_cast Nat.choose_pos nr
  have star : (Twin.star q (k-1) r : ℝ) / q.choose r = 1 - failure k r := by
    unfold failure
    rw [Twin.star,Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _)),sub_div,div_self pos.ne']
  have u := union_prob ns (by omega : 1 ≤ r) nr
  have v := union_prob ns (by omega : 1 ≤ r-1) (show r-1 ≤ q by omega)
  rw [star,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at u
  change (q:ℝ) * target k r ≤ _ at v
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at v
  have eq : (q:ℝ) = (k:ℝ)*r - 1 := by
    unfold q
    rw [Nat.cast_sub (by nlinarith : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one]
  have h : (r:ℝ)-1 ≤ (q:ℝ)*failure k r := by linarith only [eq,u]
  have p := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega) : (1:ℝ) ≤ k))
  rw [PointShare, lowWeight, div_le_div_iff₀ kp
    (add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr))]
  apply (mul_le_mul_iff_right₀ qp).mp
  linarith only [p,v]

#print axioms point_share
end Erdos1020.Slice
