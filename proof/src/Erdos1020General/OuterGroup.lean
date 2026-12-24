import Erdos1020General.OuterVector

/-! A positive price per count. The first factor pays inverse prices
and the second factor uses the original prices on expected failures. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i s q : ℕ} {a : ℕ → ℝ} {f : Row n → ℝ}

def massLaw (s m q : ℕ) := chance s (m-1) q

def points (s m q : ℕ) (a : ℕ → ℝ) :=
  weight 1 s m (fun j => massLaw s m q j*cost m j/a j)

def budget (s q : ℕ) (M : Row n) (f : Row n → ℝ) (X : Row n) (a : ℕ → ℝ) :=
  paid 1 s M f X (fun j => massLaw s M.card q j*a j)

theorem weighted (h : i ∈ Icc 1 (min s M.card)) (hm : 2 ≤ M.card)
    (b : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (w : 0 < a i) (q : ℕ) (X : Row n) :
    let t := massLaw s M.card q i
    let B := block s i M (fun Y => 1-f Y) X
    penaltyAt M (fun k => t*block s i (M.erase k) (fun Y => 1-f Y) X)
      (t*B) ≤ t*cost M.card i/a i*(t*a i*B) := by
  intro t B
  by_cases l : i < M.card
  · have u := penalty_scale (block_cost hm l (mem_Icc.mp h).1 b s X) t
    refine u.trans_eq ?_
    dsimp only [B]
    field_simp
  have v : t = 0 := by
    unfold t massLaw chance
    simp [Nat.choose_eq_zero_of_lt (by omega : M.card-1 < i)]
  rw [v,penalty_scale_zero]
  simp

theorem points_nn (ha : ∀ j, 0 < a j) (s m q : ℕ) : 0 ≤ points s m q a := by
  unfold points weight massLaw
  refine sum_nonneg fun j hj => div_nonneg (mul_nonneg (chance_nn _ _ _ _) ?_) (ha j).le
  obtain ⟨z,t⟩ := mem_Icc.mp hj
  rw [cost]
  exact div_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast
    (show 1 ≤ m by omega))) (sub_nonneg.mpr (by exact_mod_cast (show j ≤ m by omega))))

theorem budget_nn (ha : ∀ j, 0 < a j) (b : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s q : ℕ) (M X : Row n) :
    0 ≤ budget s q M f X a :=
  paid_nn b (fun j _ => mul_nonneg (chance_nn _ _ _ _) (ha j).le) X

theorem class_cost (hm : 2 ≤ M.card) (b : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (ha : ∀ j, 0 < a j) (s q : ℕ) (X : Row n) :
    penaltyAt M (fun i => loss s q (M.erase i) f X) (lost s q M f X) ≤
      points s M.card q a*budget s q M f X a := by
  let L j k := massLaw s M.card q j*block s j (M.erase k) (fun Y => 1-f Y) X
  let B j := block s j M (fun Y => 1-f Y) X
  let P j := massLaw s M.card q j*cost M.card j/a j
  let C j := massLaw s M.card q j*a j*B j
  have e := penalty_sum (M := M) (Icc 1 (min s M.card)) L
    (fun j => massLaw s M.card q j*B j) P C
    (fun j h => weighted h hm b (ha j) q X)
    (fun j hj => by
      have l := (mem_Icc.mp hj).2
      refine div_nonneg (mul_nonneg (chance_nn _ _ _ _) ?_) (ha j).le
      rw [cost]
      exact div_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast
        (show 1 ≤ M.card by omega))) (sub_nonneg.mpr (by exact_mod_cast (show j ≤ M.card by omega)))))
    (fun j _ => mul_nonneg (mul_nonneg (chance_nn _ _ _ _) (ha j).le) (block_range b _ _ _ _).1)
  have z : lost s q M f X = ∑ j ∈ Icc 1 (min s M.card), massLaw s M.card q j*B j :=
    mean_hits _ _ _ _ _
  rw [z,penaltyAt]
  unfold loss
  rw [avg_congr fun k hk =>
    congrArg (fun y => (y-(∑ j ∈ Icc 1 (min s M.card), massLaw s M.card q j*B j))^2)
      (extend_sum (M := M) hk X s q (fun Y => 1-f Y))]
  exact e

#print axioms weighted
#print axioms points_nn
#print axioms budget_nn
#print axioms class_cost
end Erdos1020.Slice.Traces.Outer
