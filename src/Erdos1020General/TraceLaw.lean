import Erdos1020General.LayerUnion
import Erdos1020General.ExteriorSqueeze

/-! Conditional means for a given number of marks. The sampling weights
use an exterior population p. The row on which we evaluate the lifted
function may be smaller, which is essential in the disjoint test. -/

open Finset EMC Erdos1020.K5M2
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n p s r i m : ℕ} {M T : Row n}

def chance (s m p i : ℕ) :=
  ((m.choose i:ℝ) * (p.choose (s-i):ℝ))/(m+p).choose s

def avoid (s m p : ℕ) := (p.choose s:ℝ)/(m+p).choose s

def block (s i : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) :=
  avg (layer i M) fun J => avg (layer (s-i) T) fun Y => f (J ∪ Y)

def hits (s p : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) :=
  ∑ i ∈ Icc 1 (min s M.card), chance s M.card p i*block s i M f T

theorem chance_nn (s m p i : ℕ) : 0 ≤ chance s m p i := by
  unfold chance
  positivity

theorem avg_swap {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → ℝ) :
    (avg A fun x => avg B (f x)) = avg B (fun y => avg A fun x => f x y) := by
  simp only [avg,← sum_div,div_div]
  rw [sum_comm,mul_comm]

theorem block_marginal (hs : s ≤ r) (ht : r ≤ T.card) (M : Row n) (i : ℕ)
    (f : Row n → ℝ) : avg (layer r T) (block s i M f) = block s i M f T := by
  unfold block
  rw [avg_swap]
  exact avg_congr fun J _ => avg_inc_marginal ht (show s-i ≤ r by omega) (fun Y => f (J ∪ Y))

theorem hits_marginal (hs : s ≤ r) (ht : r ≤ T.card) (p : ℕ)
    (M : Row n) (f : Row n → ℝ) :
    avg (layer r T) (hits s p M f) = hits s p M f T := by
  unfold hits
  rw [avg_sum_fn]
  exact sum_congr rfl fun i _ => by rw [avg_mul_left,block_marginal hs ht]

theorem sum_block (M T : Row n) (s i : ℕ) (f : Row n → ℝ) :
    (∑ J ∈ layer i M, if J.card ≤ s then ∑ Y ∈ layer (s-J.card) T, f (J ∪ Y) else 0) =
      if i ≤ s then (M.card.choose i:ℝ)*(T.card.choose (s-i):ℝ)*block s i M f T else 0 := by
  by_cases hi : i ≤ s
  · rw [ite_eq_left hi,block,← card_powersetCard,← card_powersetCard,mul_comm
      ((M.powersetCard i).card:ℝ),mul_assoc,← sum_eq_card_mul_avg, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [(mem_powersetCard.mp hJ).2,ite_eq_left hi,sum_eq_card_mul_avg]
  rw [ite_eq_right hi]
  exact sum_eq_zero fun J hJ => by rw [(mem_powersetCard.mp hJ).2,ite_eq_right hi]

theorem sampling (hd : Disjoint M T) (s : ℕ) (f : Row n → ℝ) :
    avg (layer s (M ∪ T)) f =
      avoid s M.card T.card * avg (layer s T) f + hits s T.card M f T := by
  rw [avg,card_powersetCard,card_union_of_disjoint hd,sum_layer_union hd,
    ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 0 M.card)
    (fun J hJ => mem_Icc.mpr ⟨Nat.zero_le _,card_le_card (mem_powerset.mp hJ)⟩)]
  simp only [← powersetCard_eq_filter]
  simp_rw [← show ∀ i, layer i M = M.powersetCard i from fun _ => rfl]
  simp_rw [sum_block]
  rw [← sum_filter]
  have z : ((Icc 0 M.card).filter fun i => i ≤ s) =
      insert 0 (Icc 1 (min s M.card)) := by ext i; simp; omega
  rw [z,sum_insert (by simp),add_div,sum_div]
  congr 1
  · simp [avoid,block,layer,powersetCard_zero,avg]
    ring
  exact sum_congr rfl fun i _ => by rw [chance,div_mul_eq_mul_div]

theorem total (hd : Disjoint M T) (hs : s ≤ T.card) :
    (∑ i ∈ Icc 1 (min s M.card), chance s M.card T.card i) = 1-avoid s M.card T.card := by
  have a := sampling hd s (fun _ => 1)
  have size := card_le_card (subset_union_right (s₁ := M) (s₂ := T))
  rw [avg_const (powersetCard_nonempty.mpr (hs.trans size)),
    avg_const (powersetCard_nonempty.mpr hs),mul_one] at a
  rw [eq_sub_iff_add_eq,add_comm]
  refine Eq.trans ?_ a.symm
  unfold hits
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h := le_min_iff.mp (mem_Icc.mp hi).2
  rw [block,avg_const (powersetCard_nonempty.mpr (show s-i ≤ T.card by omega)),
    avg_const (powersetCard_nonempty.mpr h.2),mul_one]

#print axioms hits_marginal
#print axioms sampling
#print axioms total
end Erdos1020.Slice.Traces
