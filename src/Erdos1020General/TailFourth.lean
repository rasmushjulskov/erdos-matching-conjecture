import Erdos1020General.LabelFourth

/-! Convexity on the two layers and a pointwise upper-tail inequality.
Only squares and fourth powers occur after clearing the factor x. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {a b x : ℝ}

theorem convex_sq (lo : 0 ≤ x) (hi : x ≤ 1) (a b : ℝ) :
    (a-x*(a-b))^2 ≤ (1-x)*a^2+x*b^2 := by
  linarith only [mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg (a-b))]

theorem convex_four (lo : 0 ≤ x) (hi : x ≤ 1) (a b : ℝ) :
    (a-x*(a-b))^4 ≤ (1-x)*a^4+x*b^4 := by
  have t := pow_le_pow_left₀ (sq_nonneg _) (convex_sq lo hi a b) 2
  linarith only [t,convex_sq lo hi (a^2) (b^2)]

theorem Obstruction.reduced_bound (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    JointAvg r (fun X Y => reduced (label k r G H) (xParam k) X Y ^ 4) ≤
      1343/1000 * energy k r G H := by
  have s : 2 ≤ k := by omega
  have hn := (off_size s (by omega) pop).2.2
  have x := (x_pos s).le
  have xl : xParam k ≤ 1 := by linarith only [x_half s]
  let c := label k r G H
  have f (j : ℕ) (hj : 3 ≤ j) (le : j ≤ r) :
      mean j (fun X => lin c X ^ 4) ≤ 1343/1000 * energy k r G H :=
    fourth_rounded (by omega) hn hj le (label_zero _ _ _ _)
      (p.small_labels hk hr pop ls small) (corner_inflation hk hr pop) small
  have test : JointAvg r (fun X Y => reduced c (xParam k) X Y ^ 4) ≤
      JointAvg r (fun X Y => (1-xParam k)*lin c X ^ 4+xParam k*lin c Y ^ 4) :=
    JointAvg.mono fun X _ Y _ => convex_four x xl (lin c X) (lin c Y)
  rw [JointAvg.add,JointAvg.scale,JointAvg.scale,JointAvg.upper,
    JointAvg.lower (show r ≤ n by omega)] at test
  refine test.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (f r (by omega) le_rfl) (sub_nonneg.mpr xl),
    mul_le_mul_of_nonneg_left (f (r-1) (by omega) (by omega)) x]

theorem excess_tail (a : ℝ) (h : 1 ≤ a) : a*(a-1) ≤ 4/27*a^4 ∧ (a-1)^2 ≤ a^4/16 := by
  have u : 0 ≤ a := by linarith
  constructor
  · linarith only [mul_nonneg (mul_nonneg u (show 0 ≤ a+3 by linarith)) (sq_nonneg (2*a-3))]
  have z : a-1 ≤ a^2/4 := by linarith only [sq_nonneg (a-2)]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) z 2]

theorem tail_pay {H U R u W q : ℝ} (xp : 0 ≤ x) (h : 0 ≤ H) (h' : H ≤ 1)
    (hu : 0 ≤ H*U) (mean : u ≤ 0) (e : U = R+u+W+x*q) :
    x*(H*R*U-H*U) ≤ (4/27*x+83/128*x^2)*R^4 + 1/40*W^2 + (2/3*x^2)*q^2 := by
  have pay : 0 ≤ (4/27*x+83/128*x^2)*R^4 + 1/40*W^2 + (2/3*x^2)*q^2 := by positivity
  rcases le_total R 1 with a | b
  · refine le_trans ?_ pay
    linarith only [mul_nonneg (mul_nonneg xp hu) (sub_nonneg.mpr a)]
  by_cases z : 0 < H
  · have pu := nonneg_of_mul_nonneg_right hu z
    have le : x*(H*R*U-H*U) ≤ x*(U*(R-1)) := by
      linarith only [mul_nonneg (mul_nonneg xp (mul_nonneg pu (sub_nonneg.mpr b)))
        (sub_nonneg.mpr h')]
    refine le.trans ?_
    obtain ⟨l,t⟩ := excess_tail R b
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left l xp,
      mul_le_mul_of_nonneg_left t (sq_nonneg x),sq_nonneg (W-20*x*(R-1)),
      mul_nonneg (sq_nonneg x) (sq_nonneg (4*q-3*(R-1))),
      mul_nonpos_of_nonpos_of_nonneg mean (mul_nonneg xp (sub_nonneg.mpr b))]
  have t := le_antisymm (le_of_not_gt z) h
  simpa [t] using pay

#print axioms Obstruction.reduced_bound
#print axioms tail_pay
end Erdos1020.Slice
