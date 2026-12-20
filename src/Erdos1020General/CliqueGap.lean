import Erdos1020General.CliqueScalar

/-! A missing upper row forces lower density above 33/125.
Consequently e < 151/250 at every obstruction with at least four rows. -/

noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

theorem bigMin_bound (hm : 5 ≤ m) (hr : 2 ≤ r) :
    bigMin m ≤ 1 - lowWeight m r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have a : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have h := affine (by omega : 3 ≤ j) hr
  have t : linear (1/(j:ℝ)) ≤ 46/125+23/(100*(j+1)) := by
    rw [linear]
    field_simp
    linarith
  rw [bigMin,Nat.cast_succ]
  linarith only [h,t]

theorem test_gap (hm : 3 ≤ m) (hr : 3 ≤ r) {e h : ℝ} (eu : e < 1)
    (he : h = upWeight (m+1) r * (1-e)) (test : cliqueTest m r e h) : 33/125 < h := by
  have rt : 2 ≤ r := by omega
  have yl : (0:ℝ) ≤ 1/r := by positivity
  have yu : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have m' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have small := upper (by omega : 4 ≤ m+1) rt
  by_cases a : m = 3
  · subst m
    obtain ⟨b,t,lo,dl⟩ := four_bounds hr
    exact scalar (by norm_num : (3:ℝ) ≤ 3) yl yu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [small]) (by linarith only [t]) b dl
      (by linarith only [t,lo]) (sign_three yu) eu he (by simpa [cliqueTest,xParam,upWeight] using test)
  have k : 4 ≤ m := by omega
  have b := third (by omega : 2 ≤ m) rt
  have dl := delta (by omega : 2 ≤ m) rt
  have du : lowWeight m r - lowWeight (m+1) r ≤ 9/100 := by
    linarith only [upper k rt,third (by omega : 2 ≤ m+1) rt]
  by_cases c : m = 4
  · subst m
    have low : lowWeight (4+1) r ≤ 256/625 :=
      (upper_limit (by decide : 3 ≤ 4) rt).trans (by norm_num [power])
    push_cast at dl
    refine scalar (by norm_num : (3:ℝ) ≤ 4) yl yu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [low]) (by linarith only [upper k rt])
      b dl du (sign_four yu) eu he ?_
    simpa [cliqueTest,xParam,upWeight] using test
  have l : 5 ≤ m := by omega
  have mp : (5:ℝ) ≤ m := by exact_mod_cast l
  have u : 1/2 ≤ aMin m := by rw [aMin,linear]; field_simp; linarith
  have v : 1/2 ≤ bigMin m := by rw [bigMin]; field_simp; linarith
  exact scalar m' yl yu u v (by norm_num) (by positivity) (by norm_num)
    (sub_le_sub_left (affine hm rt) 1) (bigMin_bound l rt) b dl du
    (sign_many l hr) eu he test

theorem bounds (m r : ℕ) (hm : 3 ≤ m) (hr : 3 ≤ r) : WeightBounds m r := by
  refine ⟨third (by omega) (by omega),?_⟩
  intro e h _ u he cl
  linarith only [test_gap hm hr u he cl]

end Erdos1020.Slice.Weights

open Finset EMC
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem Obstruction.clique_gap (p : Obstruction (k+1) r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    33/125 < mean (r-1) H ∧ excess r G H < 151/250 := by
  have t : 2 ≤ r := by omega
  have u := (p.nontrivial (by omega) t).1
  have a := Weights.test_gap hk hr u p.densities.2 (p.clique hk hr pop ls)
  refine ⟨a,?_⟩
  rw [p.densities.2,upWeight] at a
  linarith only [a,mul_le_mul_of_nonneg_right (Weights.third (by omega : 2 ≤ k+1) t)
    (sub_nonneg.mpr u.le)]

theorem gap_windows : EnergyInput → ExteriorInput → BoundsInput :=
  assemble_windows Weights.bounds

#print axioms Weights.bounds
#print axioms Obstruction.clique_gap
#print axioms gap_windows
end Erdos1020.Slice
