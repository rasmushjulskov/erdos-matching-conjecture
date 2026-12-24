import Erdos1020General.StampJob
import Erdos1020General.StampLow

/-! Reorder issued indices into the lists required by the three proved cuts.
The proofs of coverage use the concrete spots. File names and hashes play
no role in turning a receipt into an exclusion. -/
namespace Erdos1020.Stamp.Dispatch
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket

def Matches (q : Queue) (z : Region) (ids : List ℕ) : Prop :=
  (ids.map (fun i => (q i).address)) =
    (Credits.remaining Trim.withRank z).map (fun p => (z,p)) ∧
  ids.all (fun i => decide (i < length)) = true

def Complete (q : Queue) : Prop :=
  ∀ z, z ≠ Region.high → ∃ ids, Matches q z ids

variable {l : Atlas.Layouts} {q : Queue} {z : Region} {ids : List ℕ}

theorem Matches.sign (e : Matches q z ids) (s : All l q)
    (p : Spot) (hp : p ∈ Credits.remaining Trim.withRank z) : Receipt l z p := by
  have v : (z,p) ∈ (Credits.remaining Trim.withRank z).map (fun p => (z,p)) :=
    List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [← e.1] at v
  obtain ⟨i,hi,he⟩ := List.mem_map.mp v
  have h : i < length := of_decide_eq_true (List.all_eq_true.mp e.2 i hi)
  obtain ⟨hz,hp'⟩ := Prod.mk.inj he
  rw [← hz, ← hp']
  intro m r hm hr a
  exact s i h hm hr a

theorem finish (c : Atlas.Correct l) (h : Credits.Proofs) (e : Complete q)
    (s : All l q) : AnalyticInput := by
  apply Credits.finish h Trim.rank_proved
  intro z hz p hp
  obtain ⟨ids,d⟩ := e z hz
  apply Receipt.done (l := l) _ c hz
  intro m r hm hr a
  exact d.sign s p hp hm hr a

#print axioms Matches.sign
#print axioms finish
end Erdos1020.Stamp.Dispatch
