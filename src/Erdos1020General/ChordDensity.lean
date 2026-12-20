import Erdos1020General.ChordRows
import Erdos1020General.ChordWeights

/-! Counting and density normalizations used in the two row restrictions.
For a smaller problem with k rows, q = kr-1. The target is the success
probability on the lower layer of its star. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r q : ℕ} {G : Family n} {H : Row n → ℝ} {X : Row n}

def target (k r : ℕ) : ℝ :=
  (Twin.star (k*r-1) (k-1) (r-1) : ℝ) / (k*r-1).choose (r-1)
def failure (k r : ℕ) : ℝ :=
  (((k*r-1)-(k-1)).choose r : ℝ) / (k*r-1).choose r

def lowWeight (k r : ℕ) : ℝ := failure k r / (target k r + failure k r)
def upWeight (k r : ℕ) : ℝ := 1 - lowWeight k r

def Score (k r : ℕ) (g h : ℝ) :=
  upWeight k r * g + lowWeight k r * h

def Comparison (k r : ℕ) : Prop :=
  let q := k*r-1
  ∀ u v : ℕ, u * Twin.star q (k-1) (r-1) + v * (q-(k-1)).choose r ≤
      q.choose r * Twin.star q (k-1) (r-1) →
    Score k r ((u:ℝ) / q.choose r) ((v:ℝ) / q.choose (r-1)) ≤ upWeight k r

def upperTest (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  blend r G H (upWeight k r) (lowWeight k r)

def Positives (H : Row n → ℝ) : Family n := univ.filter (fun Y => 0 < H Y)

theorem target_nonneg (k r : ℕ) : 0 ≤ target k r := by unfold target; positivity

theorem failure_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < failure k r := by
  have room := ChordCut.room hk hr rfl
  exact div_pos (by exact_mod_cast Nat.choose_pos room)
    (by exact_mod_cast Nat.choose_pos (room.trans (Nat.sub_le _ _)))

theorem low_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < lowWeight k r :=
  div_pos (failure_pos hk hr) (add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr))

theorem up_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    upWeight k r = target k r / (target k r + failure k r) := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr)
  rw [upWeight,lowWeight,one_sub_div pos.ne',add_sub_cancel_right]

theorem up_nonneg (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 ≤ upWeight k r := by
  rw [up_eq hk hr]
  exact div_nonneg (target_nonneg k r) (add_nonneg (target_nonneg k r) (failure_pos hk hr).le)

theorem comparison (hk : 2 ≤ k) (hr : 2 ≤ r) : Comparison k r := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr)
  have size := (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have a : (0:ℝ) < (k*r-1).choose r := by exact_mod_cast Nat.choose_pos size
  have b : (0:ℝ) < (k*r-1).choose (r-1) := by
    exact_mod_cast Nat.choose_pos (show r-1 ≤ k*r-1 by omega)
  dsimp only [Comparison]
  intro u v h
  have le : (u:ℝ) * Twin.star (k*r-1) (k-1) (r-1) + v * ((k*r-1)-(k-1)).choose r ≤
      ((k*r-1).choose r : ℝ) * Twin.star (k*r-1) (k-1) (r-1) := by exact_mod_cast h
  rw [Score, up_eq hk hr, lowWeight]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_add, ← mul_assoc, ← mul_assoc _ (_ / (target _ _ + failure _ _)),
    mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']
  unfold target failure
  field_simp
  linarith only [le]

theorem Pair.pos_sub (h : Pair k r G H) : Positives H ⊆ Twin.eligible k r G :=
  fun _ m => h.support _ (mem_filter.mp m).2

theorem Pair.pos_uniform (h : Pair k r G H) : ∀ Y ∈ Positives H, Y.card = r-1 := by
  classical
  exact fun _ m => Twin.in_layer.mp (mem_filter.mp (h.pos_sub m)).1

theorem Pair.dom (h : Pair k r G H) (Y) : H Y ≤ ind (Positives H) Y := by
  by_cases p : 0 < H Y
  · rw [ind, ite_eq_left (show Y ∈ Positives H from mem_filter.mpr ⟨mem_univ _,p⟩)]
    exact (h.range Y).2
  rw [ind, ite_eq_right (show Y ∉ Positives H from fun m => p (mem_filter.mp m).2)]
  exact le_of_not_gt p

theorem K_count (ug : ∀ Y ∈ G, Y.card = r) (X : Row n) :
    K r univ (ind G) X = ((G.filter (Disjoint X)).card : ℝ) / Xᶜ.card.choose r := by
  have eq : ((univ \ X).powersetCard r).filter (· ∈ G) = G.filter (Disjoint X) := by
    ext Y
    rw [mem_filter, mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm]
    exact ⟨fun h => ⟨h.2,h.1.1.2⟩,fun h => ⟨⟨⟨subset_univ _,h.2⟩,ug _ h.1⟩,h.1⟩⟩
  rw [K,avg]
  simp only [ind, ← sum_filter, layer, eq, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
  rfl

theorem K_nested {S : Finset (Fin n)} (hr : r ≤ (S \ X).card) (H : Row n → ℝ) :
    K r S (nested (r-1) H) X = K (r-1) S H X :=
  avg_inc_marginal hr (Nat.sub_le _ _) H

theorem K_test (hr : r ≤ Xᶜ.card) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    K r univ (upperTest k r G H) X = Score k r (K r univ (ind G) X) (K (r-1) univ H X) := by
  unfold upperTest blend Score
  rw [K, avg_add, avg_mul_left, avg_mul_left]
  exact congrArg (fun z => upWeight k r * K r univ (ind G) X + lowWeight k r * z)
    (K_nested (X := X) (S := univ) hr H)

#print axioms comparison
#print axioms K_count
#print axioms K_test
end Erdos1020.Slice
