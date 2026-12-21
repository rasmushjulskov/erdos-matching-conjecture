import Erdos1020General.ReducePlain

/-! Recover the exterior point from the labels still available after deletion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

theorem insert_from {S X : Row n} (hd : Disjoint S X) (c : Fin n → ℝ) (p : List ℕ) :
    avg S (fun i => monomial c p (insert i X)) =
      Sampling.total (divide p) (fun a =>
        power c a.2.sum S / S.card * monomial c a.1 X) := by
  rw [avg_congr (fun i hi => mono_add c p (disjoint_left.mp hd hi)),avg_total S (divide p)
    (fun i a => c i^a.2.sum * monomial c a.1 X)]
  refine total_congr _ fun a _ => ?_
  rw [avg_mul_right]
  rfl

theorem unused_free {Y : Row n} {s : ℕ} (hy : Y ∈ layer s T)
    (c : Fin n → ℝ) (p : List ℕ) :
    avg (T \ Y) (fun i => monomial c p (insert i Y)) =
      Sampling.total (divide p) (fun a =>
        (power c a.2.sum T - power c a.2.sum Y) / ((T.card:ℝ)-s) * monomial c a.1 Y) := by
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hy
  have hd : Disjoint (T \ Y) Y := disjoint_left.mpr fun _ hj => (mem_sdiff.mp hj).2
  simp only [insert_from hd,power_diff le,card_sdiff_of_subset le,
    Nat.cast_sub (show s ≤ T.card by rw [← sz]; exact card_le_card le),sz]

theorem unused_one {Y : Row n} {s : ℕ} {i : Fin n} (off : i ∉ T) (hy : Y ∈ layer s T)
    (c : Fin n → ℝ) (p : List ℕ) :
    avg (T \ Y) (fun j => monomial c p (insert j (insert i Y))) =
      Sampling.total (divide p) (fun a =>
        (power c a.2.sum T - power c a.2.sum (insert i Y) + c i^a.2.sum) /
          ((T.card:ℝ)-s) * monomial c a.1 (insert i Y)) := by
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hy
  have hd : Disjoint (T \ Y) (insert i Y) := by
    refine disjoint_right.mpr fun j hj hj' => ?_
    rcases mem_insert.mp hj with rfl | hy
    · exact off (mem_sdiff.mp hj').1
    exact (mem_sdiff.mp hj').2 hy
  rw [insert_from hd,card_sdiff_of_subset le,Nat.cast_sub (card_le_card le),sz]
  refine total_congr _ fun a _ => ?_
  rw [power_diff le,power_insert (fun h => off (le h))]
  ring

theorem Admissible.liftBin (h : Admissible u z) {d : ℕ} (hd : d ≤ 1) (j : ℕ) (p : List ℕ) :
    u.book.bin .w d j (.raw p) =
      block r d u.M (fun X =>
        nested (r-1) u.H X * (markValue u.M u.c X^j * monomial u.c p X)) u.T := by
  rw [read_bin]
  change JointAvg r (fun X Y => zoneWeight r u.M u.T (.fixed d) X *
    (u.H Y * (markValue u.M u.c X^j * monomial u.c p X))) = _
  rw [h.frame.fixed_upper hd (fun X Y => u.H Y * (markValue u.M u.c X^j * monomial u.c p X))]
  apply congrArg (fun f => block r d u.M f u.T)
  ext X
  simp only [fromUpper,avg_mul_right,nested]

theorem Admissible.liftEmpty (h : Admissible u z) (p : List ℕ) :
    u.book.bin .w 0 0 (.raw p) =
      avg (layer (r-1) u.T) (fun Y => u.H Y *
        avg (u.T \ Y) (fun i => monomial u.c p (insert i Y))) := by
  have a := h.frame.hr
  have b := h.frame.room
  simp only [h.liftBin (Nat.zero_le 1),block_zero,pow_zero,one_mul,nested,← avg_mul_right]
  rw [inside_pair (by omega : 1 ≤ r) (by omega : r ≤ u.T.card)
    (fun X Y => u.H Y * monomial u.c p X)]
  simp only [avg_mul_left]

theorem Admissible.liftSingle (h : Admissible u z) (j : ℕ) (p : List ℕ) :
    u.book.bin .w 1 j (.raw p) =
      withMark r u.M u.T (fun i X =>
        nested (r-1) u.H X * (u.c i^j * monomial u.c p X)) := by
  rw [h.liftBin le_rfl,one_block]
  refine avg_congr fun i hi => avg_congr fun X hx => ?_
  dsimp only
  rw [mark_identity h.frame.order.disjoint hi (mem_powersetCard.mp hx).1]

#print axioms unused_free
#print axioms unused_one
#print axioms Admissible.liftEmpty
#print axioms Admissible.liftSingle
end Erdos1020.Slice.Traces.Moments
