import Erdos1020General.OuterOdds

/-! Averaging a deleted mark preserves the conditional distribution
of the other marks. The full-count term has weight zero. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i j s q : ℕ} {a : Fin n} {f : Row n → ℝ}

theorem omit_avg (h : i < M.card) (f : Row n → ℝ) :
    (avg M fun a => avg (layer i (M.erase a)) f) = avg (layer i M) f := by
  have b := avg_disj_marginal M 1 i (by omega) f
  rw [layer,powersetCard_one,K5M2.avg_map] at b
  change (avg M fun a => avg (layer i (M \ {a})) f) = _ at b
  simpa only [sdiff_singleton_eq_erase] using b

theorem omit_block (h : i < M.card) (X : Row n) (s : ℕ) (f : Row n → ℝ) :
    (avg M fun a => block s i (M.erase a) f X) = block s i M f X :=
  omit_avg h _

theorem extend_sum (h : a ∈ M) (X : Row n) (s q : ℕ) (f : Row n → ℝ) :
    hits s q (M.erase a) f X = ∑ j ∈ Icc 1 (min s M.card),
      chance s (M.card-1) q j*block s j (M.erase a) f X := by
  rw [hits,card_erase_of_mem h]
  refine sum_subset ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj hn
    rw [mem_Icc] at hj hn
    have e : M.card-1 < j := by omega
    rw [chance,Nat.choose_eq_zero_of_lt e]
    simp

theorem mean_hits (M X : Row n) (s q : ℕ) (f : Row n → ℝ) :
    (avg M fun a => hits s q (M.erase a) f X) =
    ∑ j ∈ Icc 1 (min s M.card), chance s (M.card-1) q j*block s j M f X := by
  rw [avg_congr fun a ha => extend_sum ha X s q f,K5M2.avg_sum_fn]
  refine sum_congr rfl fun j hj => ?_
  rw [avg_mul_left]
  by_cases e : j < M.card
  · rw [omit_block e]
  have v := mem_Icc.mp hj
  rw [chance,Nat.choose_eq_zero_of_lt (by omega : M.card-1 < j)]
  simp

def lost (s q : ℕ) (M : Row n) (f : Row n → ℝ) (X : Row n) :=
  avg M fun a => loss s q (M.erase a) f X

theorem bar_debt (p : Frame m r M T) (X : Row n) (G : Family n) (H : Row n → ℝ) :
    barDebt m r M T G H X = price m r*lost r (T.card-r+1) M (ind G) X +
      lost (r-1) (T.card-r+1) M H X := by
  have hr := p.hr
  rw [barDebt]
  unfold debt
  rw [avg_congr fun i _ => normalized (M := M.erase i) (p := T.card-r+1)
    (T := X) (G := G) (H := H) p.hm (show 2 ≤ r by omega),avg_add,avg_mul_left]
  rfl

theorem zero_rate (p : Frame m r M T) (hs : s ≤ r) (hj : j ≤ min s m) :
    chance s (m-1) (T.card-r+1) j*avoid s m T.card ≤
    chance s m T.card j*avoid s (m-1) (T.card-r+1) := by
  rw [← first_chance,← first_chance]
  exact dropping p hs (Nat.zero_le j) hj

theorem lost_le (p : Frame m r M T) (hs : s ≤ r)
    (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (X : Row n) :
    lost s (T.card-r+1) M f X*avoid s m T.card ≤
    loss s T.card M f X*avoid s (m-1) (T.card-r+1) := by
  rw [lost]
  unfold loss
  rw [mean_hits,hits,p.size,sum_mul,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mul_right_comm,mul_right_comm (chance s m T.card j)]
  exact mul_le_mul_of_nonneg_right (zero_rate p hs (mem_Icc.mp hj).2)
    (block_range hf _ _ _ _).1

#print axioms omit_avg
#print axioms mean_hits
#print axioms bar_debt
#print axioms zero_rate
#print axioms lost_le
end Erdos1020.Slice.Traces.Outer
