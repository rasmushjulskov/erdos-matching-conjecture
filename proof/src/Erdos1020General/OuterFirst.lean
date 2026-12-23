import Erdos1020General.OuterLabel
import Erdos1020General.MarkOrdered
import Erdos1020General.MarkMono

/-! Use the first exterior point to dominate both the upper and the lifted lower conditional means. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i j : Fin n} {s : ℕ} {f : Row n → ℝ}

theorem first_link (dec : Decreasing f) (b : First T i)
    (hs : 1 ≤ s) (ht : s ≤ T.card) (hj : j ∈ T) : link s f T j ≤ link s f T i := by
  rcases (b.below _ hj).eq_or_lt with rfl|e
  · exact le_rfl
  exact ordered_links (fun _ _ _ _ h _ _ => dec.compare h) hs ht b.mem hj e

theorem first_mean (dec : Decreasing f) (b : First T i)
    (hs : 1 ≤ s) (ht : s < T.card) : avg (layer s T) f ≤ link s f T i := by
  have early : Earlier {i} (T.erase i) := by
    intro k hk j hj
    rw [mem_singleton.mp hk]
    exact lt_of_le_of_ne (b.below _ (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm
  have u : s ≤ (T.erase i).card := by rw [card_erase_of_mem b.mem]; omega
  have z := last_ceiling dec early (mem_singleton_self i) hs u
  unfold lastCost worst at z
  rw [avg_sub,avg_const (powersetCard_nonempty.mpr (by omega : s-1 ≤ (T.erase i).card))] at z
  have v : avg (layer s (T.erase i)) f ≤ link s f T i := by
    rw [link]; linarith only [z]
  have tp : 0 < T.card := by omega
  have a : (s:ℝ)/T.card ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ht.le)
  rw [condition b.mem hs]
  linarith only [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr a)]

theorem nested_link (p : Frame m r M T) (o : Pair (m+1) r G H) (b : First T i)
    (hj : j ∈ T) : link r (nested (r-1) H) T j ≤ link (r-1) H T i := by
  have hr := p.hr
  have hm := p.hm
  have h := p.room
  have a := first_link o.dec b (by omega : 1 ≤ r-1) (by omega) hj
  have v := first_mean o.dec b (by omega : 1 ≤ r-1) (by omega)
  have x := x_pos hm
  have d : 0 ≤ dropRate m r := by unfold dropRate; positivity
  have g : dropRate m r ≤ 1 := by
    rw [dropRate,div_le_one (by positivity)]
    linarith only [Rgap hm hr,show R r ≤ 1 by rw [R]; exact sub_le_self _ (by positivity),
      show (3:ℝ) ≤ r by exact_mod_cast hr]
  rw [p.link_nested hj]
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr g),mul_le_mul_of_nonneg_left v d]

theorem W_link (p : Frame m r M T) (o : Pair (m+1) r G H) (b : First T i)
    (hj : j ∈ T) : link r (W m r G H) T j ≤
      (1-lowerFail (m+1) r)*link r (ind G) T i+lowerFail (m+1) r*link (r-1) H T i := by
  have hr := p.hr
  have h := p.room
  have F := lower_lt p.hm (by omega : 2 ≤ r)
  have v := lower_pos p.hm (by omega : 2 ≤ r)
  have q : link r (W m r G H) T j =
      (1-lowerFail m r)*link r (ind G) T j+lowerFail m r*link r (nested (r-1) H) T j := by
    unfold link
    rw [← avg_mul_left,← avg_mul_left,← avg_add]
    refine avg_congr fun X hx => ?_
    have a := mem_powersetCard.mp hx
    have no : j ∉ X := fun k => notMem_erase j _ (a.1 k)
    have l : insert j X ∈ layer r T := mem_powersetCard.mpr
      ⟨insert_subset hj (a.1.trans (erase_subset _ _)),by rw [card_insert_of_notMem no,a.2]; omega⟩
    rw [W,full l]
    rfl
  rw [q]
  have z := first_link (decreasing_ind o.shifted) b (by omega : 1 ≤ r) (by omega) hj
  linarith only [mul_le_mul_of_nonneg_left z (sub_pos.mpr F).le,
    mul_le_mul_of_nonneg_left (nested_link p o b hj) v.le,
    mul_nonneg (sub_nonneg.mpr (lower_drop p.hm (by omega : 2 ≤ r)))
      (sub_nonneg.mpr (link_increase o (by omega : 2 ≤ r) (by omega) b.mem))]

#print axioms first_link
#print axioms first_mean
#print axioms nested_link
#print axioms W_link
end Erdos1020.Slice.Traces.Outer
