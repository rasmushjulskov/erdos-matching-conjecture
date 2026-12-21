import Erdos1020General.MarkBudget

/-! The sum of the failure charges on the marks counts each failure
with its multiplicity. Singleton failures are the only ones of
multiplicity one. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s d m r : ℕ} {M T : Row n} {f : Row n → ℝ}

def countMark (M X : Row n) := (M ∩ X).card
def share (s : ℕ) (M T : Row n) (f : Row n → ℝ) (d : ℕ) :=
  chance s M.card T.card d * block s d M (fun X => 1-f X) T

theorem count_eq {J X : Row n} (hd : Disjoint M T) (hj : J ⊆ M) (hx : X ⊆ T) :
    countMark M (J ∪ X) = J.card := by
  rw [countMark,inter_union_distrib_left,inter_eq_right.mpr hj,
    disjoint_iff_inter_eq_empty.mp (hd.mono_right hx),union_empty]

theorem count_empty {X : Row n} (hd : Disjoint M T) (hx : X ⊆ T) : countMark M X = 0 := by
  rw [countMark,disjoint_iff_inter_eq_empty.mp (hd.mono_right hx),card_empty]

theorem count_block (hd : Disjoint M T) (s d : ℕ) (w : ℕ → ℝ) (f : Row n → ℝ) :
    block s d M (fun X => w (countMark M X)*f X) T = w d * block s d M f T := by
  rw [block,block,← avg_mul_left]
  refine avg_congr fun J hj => ?_
  obtain ⟨jm,sz⟩ := mem_powersetCard.mp hj
  rw [← avg_mul_left]
  exact avg_congr fun X hx => by rw [count_eq hd jm (mem_powersetCard.mp hx).1,sz]

theorem split_count (hd : Disjoint M T) (s : ℕ) (w : ℕ → ℝ) (f : Row n → ℝ) :
    avg (layer s (M ∪ T)) (fun X => w (countMark M X)*f X) =
      w 0 * (avoid s M.card T.card * avg (layer s T) f) +
      ∑ d ∈ Icc 1 (min s M.card), w d * (chance s M.card T.card d*block s d M f T) := by
  rw [sampling hd,hits]
  congr 1
  · rw [mul_left_comm (w 0)]
    congr 1
    rw [← avg_mul_left]
    exact avg_congr fun X hx => by rw [count_empty hd (mem_powersetCard.mp hx).1]
  exact sum_congr rfl fun d _ => by rw [count_block hd,mul_left_comm]

theorem count_indicator (M X : Row n) :
    ∑ i ∈ M, atLabel i X = (countMark M X:ℝ) := by
  simp only [atLabel,← sum_filter,countMark,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]

theorem count_sum (hd : Disjoint M T) (all : M ∪ T = univ) (s : ℕ) (f : Row n → ℝ) :
    ∑ i ∈ M, missSite s f i =
      ∑ d ∈ Icc 1 (min s M.card), (d:ℝ)*share s M T f d := by
  have a := split_count hd s (fun d => (d:ℝ)) (fun X => 1-f X)
  rw [all,Nat.cast_zero,zero_mul,zero_add] at a
  refine Eq.trans ?_ a
  unfold missSite site ip dot space
  rw [← K5M2.avg_sum_fn (layer s univ) M (fun i X => (1-f X)*atLabel i X)]
  exact avg_congr fun X _ => by rw [← mul_sum,count_indicator,mul_comm]

theorem share_nn (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (M T : Row n) (d : ℕ) :
    0 ≤ share s M T f d :=
  mul_nonneg (chance_nn _ _ _ _) (block_range rf M T s d).1

theorem count_bounds (hd : Disjoint M T) (all : M ∪ T = univ)
    (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) :
    2*loss s T.card M f T-chance s M.card T.card 1*single s M f T ≤
      ∑ i ∈ M, missSite s f i ∧
    ∑ i ∈ M, missSite s f i ≤ s*loss s T.card M f T := by
  rw [count_sum hd all]
  have z : loss s T.card M f T = ∑ d ∈ Icc 1 (min s M.card), share s M T f d := rfl
  change 2*loss s T.card M f T-share s M T f 1 ≤ _ ∧ _
  rw [z,mul_sum,mul_sum]
  constructor
  · rw [sub_le_comm,← sum_sub_distrib]
    apply le_trans (b := ∑ d ∈ Icc 1 (min s M.card), if d=1 then share s M T f 1 else 0)
    · refine sum_le_sum fun d hd' => ?_
      split
      · subst d
        push_cast
        exact le_of_eq (by ring)
      have t := (mem_Icc.mp hd').1
      have u : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right u (share_nn rf _ _ _ _))
    rw [sum_ite_eq']
    split
    · exact le_rfl
    exact share_nn rf _ _ _ _
  exact sum_le_sum fun d h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_min_iff.mp (mem_Icc.mp h).2).1)
      (share_nn rf _ _ _ _)

#print axioms split_count
#print axioms count_sum
#print axioms count_bounds
end Erdos1020.Slice.Traces
