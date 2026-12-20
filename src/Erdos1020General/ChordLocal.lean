import Erdos1020General.ChordLine
import Erdos1020General.ChordInterior

/-! The local problem at k,r is exactly the classification of real
pairs on the equality line. One predicate captures both sharpness
and the exclusion of every trimmed violation. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem Pair.pos_shifted (h : Pair k r G H) : IsLeftShifted (Positives H) := by
  intro i j lt Y hy hj hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hy).2 (h.dec Y _ _ lt hj hi)⟩

theorem Pair.total_dom (h : Pair k r G H) :
    ∑ Y ∈ Twin.layer n (r-1), H Y ≤ ((Positives H).card:ℝ) := by
  rw [← count_sum h.pos_uniform]
  exact sum_le_sum fun Y _ => h.dom Y

theorem OnLine.at_star (h : OnLine k r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    Twin.star n (k-1) r ≤ G.card := by
  by_contra! less
  have cap := ChordCut.to_star hk hr pop h.uniform h.pos_sub less.le
  have a : ∑ Y ∈ Twin.layer n (r-1), H Y ≤ (Twin.star n (k-1) (r-1) : ℝ) :=
    h.total_dom.trans (by exact_mod_cast cap)
  have size := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have pos : 0 < Twin.star n (k-1) (r-1) := by
    have e := ChordCut.strict_lower hk hr pop
    unfold ChordCut.avoidance at e
    have b : (0:ℚ) < n.choose (r-1) := by
      exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
    exact Nat.sub_pos_of_lt (by exact_mod_cast (div_lt_one b).mp e)
  have b : (G.card:ℝ) < Twin.star n (k-1) r := by exact_mod_cast less
  have split := Twin.star_split n (k-1) r
  have eq := (balance_iff hk hr pop h.uniform H).mp h.balance
  have id : (Twin.star n (k-1) r:ℝ) + (n-(k-1)).choose r = n.choose r := by exact_mod_cast split
  rw [← id] at eq
  have ps : 0 < (Twin.star n (k-1) (r-1):ℝ) := by exact_mod_cast pos
  linarith only [eq,mul_lt_mul_of_pos_right b ps,
    mul_le_mul_of_nonneg_right a (Nat.cast_nonneg ((n-(k-1)).choose r) : (0:ℝ) ≤ _)]

theorem Classifies.chord (c : Classifies k r) (hk : 2 ≤ k) (hr : 2 ≤ r) : LSStatement k r := by
  apply ChordCut.iff_empty.mpr
  constructor
  intro w
  rcases c _ _ (OnLine.cut hk hr rfl w) with eq | st
  · have h := w.nonfull hr rfl
    rw [eq,Twin.layer_size] at h
    exact h.false
  exact (w.upper_excess hk hr rfl).ne' st.card

theorem Classifies.sharp (c : Classifies k r) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Rigidity.TightChord k r (k*r-1) := by
  intro G H sh u sl sub eq
  exact c _ _ (OnLine.actual hk hr rfl sh u sl sub eq)

theorem local_equivalence (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Classifies k r ↔ LSStatement k r ∧ Rigidity.TightChord k r (k*r-1) := by
  constructor
  · exact fun c => ⟨c.chord hk hr,c.sharp hk hr⟩
  rintro ⟨ls,tight⟩ G H p
  apply tight G (Positives H) p.shifted p.uniform p.pos_shifted p.pos_sub
  apply le_antisymm
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card p.pos_sub)) _)
      (ls G p.shifted p.uniform)
  have eq := (balance_iff hk hr rfl p.uniform H).mp p.balance
  have le := mul_le_mul_of_nonneg_right p.total_dom
    (Nat.cast_nonneg ((k*r-1-(k-1)).choose r) : (0:ℝ) ≤ _)
  have b := eq.ge.trans (add_le_add_right le _)
  exact_mod_cast b

#print axioms OnLine.at_star
#print axioms local_equivalence
end Erdos1020.Slice
