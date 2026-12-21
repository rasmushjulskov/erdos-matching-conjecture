import Erdos1020General.SectionCompare

/-! The two lower-row contributions to the first mixed moment. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def offMean (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  avg (layer (r-1) (ground a)) H
def lastMean (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  avg (layer (r-1-1) (ground a)) (part a H)
def c00 (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  dot (layer (r-1) (ground a)) H (K (r-1) (ground a) H)
def c01 (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  dot (layer (r-1-1) (ground a)) (part a H) (K (r-1) (ground a) H)

theorem sub_room (a : Fin n) (h : 2*r ≤ n) : r-1+(r-1) ≤ (ground a).card := by
  rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega

theorem c01_le (a : Fin n) (hr : 2 ≤ r) (room : 2*r ≤ n) (p : Pair k r G H) :
    c01 r a H ≤ lastMean r a H * offMean r a H := by
  have cap := sub_room a room
  exact through (by omega : 1 ≤ r-1) (by omega : r-1-1+(r-1) ≤ (ground a).card)
    (notMem_erase _ _) p.dec p.dec

theorem off_penalty (a : Fin n) (room : 2*r ≤ n) (k : ℕ) (H : Row n → ℝ) :
    dot (layer (r-1) (ground a)) H (penalty k r a H) =
      (1-lowWeight k r * R r) * c00 r a H + lowWeight k r * R r * c01 r a H := by
  have e : dot (layer (r-1) (ground a)) H
      (K (r-1) (ground a) (liftPart r a H)) = c01 r a H := by
    rw [liftPart,shorten_right (sub_room a room) (Nat.sub_le _ _),comm,dotK,comm]
    rfl
  unfold penalty
  rw [← e,c00]
  unfold dot
  simp_rw [mul_add,mul_left_comm (H _),avg_add,avg_mul_left]

theorem last_pay (a : Fin n) (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    1/(k:ℝ) * (upWeight k r * lastMean r a H - c01 r a H) ≤
      dot (layer (r-1-1) (ground a)) (part a H) (part a (value k r G H)) := by
  unfold lastMean c01 dot
  rw [← avg_mul_left,← avg_sub,← avg_mul_left]
  refine avg_mono fun Y _ => ?_
  by_cases h : 0 < H (insert a Y)
  · have s := through_lower hk hr pop ls p h
    rw [extension (p.off_size_lower hk hr pop h).2,K_erase] at s
    unfold part ground
    linarith only [mul_le_mul_of_nonneg_left s h.le]
  have z := le_antisymm (le_of_not_gt h) (p.range _).1
  simp [part,z]

theorem off_pay (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    (1-1/(k:ℝ)/lowWeight k r) *
        dot (layer (r-1-1) (ground a)) (part a H) (part a (value k r G H)) +
      (1/(k:ℝ)) * (upWeight k r * offMean r a H -
        ((1-lowWeight k r * R r) * c00 r a H + lowWeight k r * R r * c01 r a H)) ≤
      dot (layer (r-1) (ground a)) H (value k r G H) := by
  have le : 1/(k:ℝ) ≤ lowWeight k r := point_share hk hr
  have pos := sub_nonneg.mpr ((div_le_one (low_pos hk hr)).mpr le)
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (transfer hk hr pop ha ls p) pos) _)
  rw [← off_penalty a (off_size hk hr pop).2.2]
  unfold dot offMean
  rw [← avg_mul_left,← avg_mul_left,← avg_sub,← avg_mul_left,← avg_add]
  refine avg_mono fun Y hy => ?_
  by_cases h : 0 < H Y
  · have out : a ∉ Y := fun e => notMem_erase _ _ ((mem_powersetCard.mp hy).1 e)
    have s := away_lower hk hr pop ls p h out (ha.last Y)
    rw [extension (p.off_size_lower hk hr pop h).2] at s
    unfold part
    linarith only [mul_le_mul_of_nonneg_left s h.le]
  have z := le_antisymm (le_of_not_gt h) (p.range _).1
  simp [z]

#print axioms c01_le
#print axioms off_penalty
#print axioms last_pay
#print axioms off_pay
end Erdos1020.Slice.Ordered.Sections
