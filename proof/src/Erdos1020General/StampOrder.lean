import Erdos1020General.StampExchange
import Erdos1020General.StampArchive

/-! Compare packed columns after ordering their coefficient groups. Sorting
is only used for the proof of equality of scores. Neither table is modified. -/

namespace Erdos1020.Stamp.Archive
open Symbolic Slice.SignWitness.Replay
variable {n : ℕ} {u v : Columns}

def reordered (u v : Columns) (i : ℕ) :=
  decide (labels (Exchange.ordered (u i)) = labels (Exchange.ordered (v i)))

theorem exchange (P : Array Frac) (e : every (reordered u v) 0 n = true) :
    Exchange ⟨P,vec n u⟩ ⟨P,vec n v⟩ := by
  refine ⟨rfl,?_⟩
  simp only [vec_list,Slice.SignWitness.Replay.part,List.map_map]
  apply List.map_congr_left
  intro i hi
  have h : reordered u v i = true := every_at e (by simpa [List.mem_range'_1] using hi)
  exact labels_inj (of_decide_eq_true h)

#print axioms exchange
end Erdos1020.Stamp.Archive
