import Erdos1020General.LinkPriceSlots
import Erdos1020General.StampQueue

/-! Filtering uses the address in the issued Lean term at each
original index. Digests do not enter either predicate. -/

namespace Erdos1020.Stamp.Dispatch.Link
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim

def skipped (c : Mode) (q : Queue) (i : ℕ) := skip c (q i).region (q i).spot
def removed (c : Mode) (q : Queue) := (List.range length).filter (skipped c q)
def kept (c : Mode) (q : Queue) := (List.range length).filter fun i => !(skipped c q i)
def scheduled (c : Mode) (q : Queue) := (removed c q).filter fun i => decide (i < first)

theorem sizes (c : Mode) (q : Queue) :
    (kept c q).length + (removed c q).length = length :=
  (partition_size (List.range length) (skipped c q)).trans (List.length_range)

theorem locate (c : Mode) {q : Queue} {z : Region} {ids : List ℕ} {p : Spot}
    (addresses : ids.map (fun i => (q i).address) =
      (Credits.remaining withRank z).map (fun p => (z,p)))
    (bound : ids.all (fun i => decide (i < length)) = true)
    (hp : p ∈ Credits.remaining withLink z) :
    ∃ i ∈ kept c q, (q i).address = (z,p) := by
  obtain ⟨prior,left⟩ := needed c hp
  have v : (z,p) ∈ (Credits.remaining withRank z).map (fun p => (z,p)) :=
    List.mem_map.mpr ⟨p,prior,rfl⟩
  rw [← addresses] at v
  obtain ⟨i,hi,e⟩ := List.mem_map.mp v
  have h : i < length := of_decide_eq_true (List.all_eq_true.mp bound i hi)
  obtain ⟨u,w⟩ := Prod.mk.inj e
  exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr h,by simp [skipped,u,w,left]⟩,e⟩

theorem kept_spec {c : Mode} {q : Queue} {i : ℕ} :
    i ∈ kept c q ↔ i < length ∧ i ∉ removed c q := by
  simp only [kept,removed,List.mem_filter,List.mem_range]
  cases h : skipped c q i <;> simp

def suffix (c : Mode) :=
  (List.range' first (length-first)).filter fun i => !(skipped c issued i)

theorem suffix_spec {c : Mode} {i : ℕ} :
    i ∈ suffix c ↔ first ≤ i ∧ i ∈ kept c issued := by
  simp only [suffix,List.mem_filter,List.mem_range'_1,kept,List.mem_range]
  have e : first+(length-first) = length := by decide
  rw [e,and_assoc]

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem delta_slots :
    (removed .delta issued).length = 77 ∧
    scheduled .delta issued = [241,243,246,247,248,249] := by decide +kernel

theorem full_slots :
    (removed .full issued).length = 182 ∧
    scheduled .full issued = [241,243,246,247,248,249,250,251,252,253] := by decide +kernel

theorem delta_size : (kept .delta issued).length = 4532 := by
  have v := sizes .delta issued
  rw [delta_slots.1,length] at v
  omega

theorem full_size : (kept .full issued).length = 4427 := by
  have v := sizes .full issued
  rw [full_slots.1,length] at v
  omega

theorem delta_suffix : (suffix .delta).length = 264 := by decide +kernel
theorem full_suffix : (suffix .full).length = 163 := by decide +kernel

#print axioms suffix_spec
#print axioms delta_suffix
#print axioms full_suffix
#print axioms locate
#print axioms kept_spec
#print axioms sizes
#print axioms delta_slots
#print axioms full_slots
#print axioms delta_size
#print axioms full_size
end Erdos1020.Stamp.Dispatch.Link
