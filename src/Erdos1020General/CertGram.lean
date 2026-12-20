import Erdos1020General.ChordJoint

/-! The sign of a Gram multiplier. The reader stores the lower
triangle once, and doubles the off-diagonal entries before summing. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {ι J B E : Type*} [Fintype ι] [Fintype J] [Fintype B] [Fintype E]

def gram (R : ι → J → ℝ) (i j : ι) := ∑ t, R i t * R j t

def pairing (R : ι → J → ℝ) (M : ι → ι → ℝ) :=
  ∑ i, ∑ j, gram R i j * M i j

omit [Fintype ι] in
theorem gram_symm (R : ι → J → ℝ) (i j : ι) : gram R i j = gram R j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem pairing_eq (R : ι → J → ℝ) (M : ι → ι → ℝ) :
    pairing R M = ∑ t, form (fun i => R i t) (fun i => R i t) M := by
  unfold pairing gram form
  simp only [sum_mul, mul_sum, mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pairing_nonneg (R : ι → J → ℝ) {M : ι → ι → ℝ} (p : Positive M) :
    0 ≤ pairing R M := by
  rw [pairing_eq]
  exact sum_nonneg fun _ _ => p _

variable [LinearOrder ι]

def triangular (R : ι → J → ℝ) (i j : ι) :=
  if j < i then 2 * gram R i j else if j = i then gram R i j else 0

def lowerSum (W M : ι → ι → ℝ) :=
  ∑ i, ∑ j ∈ univ.filter (· ≤ i), W i j * M i j

theorem lower_full (R : ι → J → ℝ) (M : ι → ι → ℝ) :
    lowerSum (triangular R) M = ∑ i, ∑ j, triangular R i j * M i j := by
  refine sum_congr rfl fun i _ => sum_subset (filter_subset _ _) fun j _ h => ?_
  have lt : i < j := lt_of_not_ge (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))
  simp [triangular,lt.not_gt,lt.ne']

omit [Fintype ι] in
theorem triangular_sum (R : ι → J → ℝ) (i j : ι) :
    triangular R i j + triangular R j i = 2 * gram R i j := by
  rcases lt_trichotomy i j with lt | rfl | lt
  · simp [triangular,lt,lt.not_gt,lt.ne',gram_symm R j i]
  · simp [triangular,two_mul]
  simp [triangular,lt,lt.not_gt,lt.ne']

theorem triangle_eq (R : ι → J → ℝ) (M : ι → ι → ℝ) (s : ∀ i j, M i j = M j i) :
    lowerSum (triangular R) M = pairing R M := by
  rw [lower_full]
  have e : (∑ i, ∑ j, triangular R i j * M i j) =
      ∑ i, ∑ j, triangular R j i * M i j := by
    conv_lhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (_ * ·) (s j i)
  apply (mul_right_inj' (show (2:ℝ) ≠ 0 by norm_num)).mp
  rw [two_mul]
  conv_lhs => rhs; rw [e]
  unfold pairing
  simp only [← sum_add_distrib, mul_sum, ← add_mul, triangular_sum, mul_assoc]

theorem block_nonneg (R : ι → J → ℝ) {M : ι → ι → ℝ}
    (p : Positive M) (s : ∀ i j, M i j = M j i) : 0 ≤ lowerSum (triangular R) M := by
  rw [triangle_eq R M s]
  exact pairing_nonneg R p

structure Block where
  rows : ℕ
  cols : ℕ
  M : Fin rows → Fin rows → ℝ
  R : Fin rows → Fin cols → ℝ
  symm : ∀ i j, M i j = M j i
  psd : Positive M

def Block.value (b : Block) := lowerSum (triangular b.R) b.M

theorem sos_nonneg (b : B → Block) (q w : E → ℝ) (eq : ∀ e, q e = 0) :
    0 ≤ (∑ j, (b j).value) + ∑ e, w e * q e := by
  simp only [eq,mul_zero,sum_const_zero,add_zero]
  exact sum_nonneg fun j _ => block_nonneg (b j).R (b j).psd (b j).symm

#print axioms triangle_eq
#print axioms sos_nonneg
end Erdos1020.Slice.Certificate
