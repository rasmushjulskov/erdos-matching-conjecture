import Erdos1020General.LowLineFourJoin
import Erdos1020General.StampLowBase
import Erdos1020General.StampIssuedAll
import Erdos1020General.StampBatchPilotsThree
import Erdos1020General.StampBatchSlots42To48
import Erdos1020General.StampBatchSlots48To56
import Erdos1020General.StampBatchSlots56To64
import Erdos1020General.StampBatchSlots64To72
import Erdos1020General.StampBatchSlots72To80
import Erdos1020General.StampBatchSlots88Except93And94
import Erdos1020General.StampBatchSlots88To96
import Erdos1020General.StampBatchSlots96To104
import Erdos1020General.StampBatchSlots104To106

/-! The low line at three marks replaces two of the first 64 point proofs.
The two neighbouring batches and the three pilots keep their original numbers. -/
namespace Erdos1020.Stamp.Dispatch.StampLow65
open Link Slice Erdos1020.LowLine

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

def earlier : List ℕ :=
  (List.range' 50 38 ++ [88,89,90,91,92,95]) ++ List.range' 96 18

theorem consumed : (earlier ++ three).length = 65 := by decide +kernel

theorem early : LowLineFourJoin.trim (List.range 114) = earlier := by decide +kernel

theorem pending_count : LowLineFourJoin.later.length = 2704 := LowLineFourJoin.left

/-- Only the 101 later positions affect the open premise of StampLow67. -/
def removed := interval 1269 1298 ++ interval 1451 1523

theorem later_split : (LowLineFourJoin.later ++ removed).Perm LowLineJoin.later := by
  let keep := fun i : ℕ => !(decide (1269 ≤ i ∧ i < 1298 ∨ 1451 ≤ i ∧ i < 1523))
  have a : LowLineJoin.later.filter keep = LowLineFourJoin.later := by
    unfold keep
    decide +kernel
  have b : LowLineJoin.later.filter (fun i => !(keep i)) = removed := by
    unfold keep
    decide +kernel
  rw [← a, ← b]
  exact List.filter_append_perm keep LowLineJoin.later

theorem received : Signed Atlas.declared issued earlier := by
  have lo : Batch Atlas.declared issued 50 88 :=
    (StampBatchSlots42To48.accepted.join StampBatchSlots48To56.accepted).join
      ((StampBatchSlots56To64.accepted.join StampBatchSlots64To72.accepted).join
        StampBatchSlots72To80.accepted)
  have hi : Batch Atlas.declared issued 96 114 :=
    StampBatchSlots88To96.accepted.join
      (StampBatchSlots96To104.accepted.join StampBatchSlots104To106.accepted)
  exact (lo.signed.append StampBatchSlots88Except93And94.accepted).append hi.signed

theorem input_from_rest (s : Signed Atlas.declared issued LowLineFourJoin.later) : AnalyticInput := by
  apply LowLineFourJoin.assembled Atlas.declared_tables LowBase.credits
  intro i hi m r hm hr e
  obtain ⟨old,keep⟩ := LowLineFourJoin.trim_iff.mp hi
  by_cases h : i < 114
  · have mem : i ∈ LowLineFourJoin.trim (List.range 114) :=
      LowLineFourJoin.trim_iff.mpr ⟨List.mem_range.mpr h,keep⟩
    rw [early] at mem
    exact received i mem hm hr e
  by_cases p : i ∈ three
  · exact StampBatchPilotsThree.accepted i p hm hr e
  have ht : i ∈ tailAt 106 := by
    rw [LowBase.tail]
    exact (pending_spec (by decide)).mpr ⟨Nat.le_of_not_gt h,old,p⟩
  have hit : i ∈ LowLineFourJoin.later := by
    rw [← LowLineFourJoin.remaining]
    exact LowLineFourJoin.trim_iff.mpr ⟨ht,keep⟩
  exact s i hit hm hr e

theorem final_problem (s : Signed Atlas.declared issued LowLineFourJoin.later) : Problem :=
  (input_from_rest s).problem

theorem exact_problem (s : Signed Atlas.declared issued LowLineFourJoin.later)
    (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) :=
  final_problem s r hr n k hk hrk

theorem all_sizes (s : Signed Atlas.declared issued LowLineFourJoin.later)
    (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) : EMCStatement r k :=
  (input_from_rest s).all_positive r k hr hk

theorem extremizers (s : Signed Atlas.declared issued LowLineFourJoin.later)
    {n k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    {F : Family n} (u : ∀ X ∈ F, X.card = r) :
    (¬ F.HasHypergraphMatching k ∧ F.card = f n r k) ↔ Rigidity.Winners k r F :=
  Rigidity.characterization (input_from_rest s) hk hr u

#print axioms consumed
#print axioms early
#print axioms pending_count
#print axioms later_split
#print axioms received
#print axioms input_from_rest
#print axioms final_problem
#print axioms exact_problem
#print axioms all_sizes
#print axioms extremizers
end Erdos1020.Stamp.Dispatch.StampLow65
