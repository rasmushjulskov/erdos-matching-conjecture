import Erdos1020General.KneserStep

/-! A moved edge fixes the orientation of all ambiguous pairs.
This uses just the one-step membership rules for singleton compression. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n t : ℕ} {F : Family n} {a X W : Finset (Fin n)} {i j : Fin n}

lemma unchanged (ha : a ∈ F) (off : j ∉ a) : a ∈ 𝓒 {i} {j} F := by
  apply UV.mem_compression.mpr
  exact .inl ⟨ha,by rwa [UV.compress,ite_eq_right (fun h => off (singleton_subset_iff.mp h.2))]⟩

lemma retained (ha : a ∈ 𝓒 {i} {j} F) (off : i ∉ a) : a ∈ F := by
  by_contra no
  exact off (singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem ha no))

lemma was_moved (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a) (out : insert i (a.erase j) ∉ F) :
    a ∉ 𝓒 {i} {j} F ∧ insert i (a.erase j) ∈ 𝓒 {i} {j} F := by
  rw [← slide hj hi] at out ⊢
  refine ⟨?_,UV.compress_mem_compression ha⟩
  intro h
  rcases UV.mem_compression.mp h with h | h
  · exact out h.2
  exact h.1 ha

lemma previous (ix : i ∉ X) (m : insert i X ∈ 𝓒 {i} {j} F) (out : insert i X ∉ F) :
    insert j X ∈ F := by
  obtain ⟨Y,hy,e⟩ := (UV.mem_compression.mp m).resolve_left (fun h => out h.1) |>.2
  have move : Disjoint ({i} : Finset (Fin n)) Y ∧ ({j} : Finset (Fin n)) ≤ Y := by
    by_contra no
    rw [UV.compress,ite_eq_right no] at e
    exact out (e ▸ hy)
  have no := disjoint_singleton_left.mp move.1
  have yes := singleton_subset_iff.mp move.2
  rw [slide yes no] at e
  have h := congrArg (fun S : Finset (Fin n) => S.erase i) e
  rw [erase_insert (fun e => no (mem_of_mem_erase e)),erase_insert ix] at h
  rwa [← h,insert_erase yes]

theorem orientation (hw : 2*t < W.card) (iw : i ∉ W)
    (all : ∀ X ⊆ W, X.card = t → insert i X ∈ 𝓒 {i} {j} F)
    (conflict : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = t → Y.card = t →
      Disjoint X Y → insert i X ∈ F → insert j Y ∈ F → False)
    (sa : a ⊆ W) (ca : a.card = t) (ha : insert i a ∉ F)
    (sx : X ⊆ W) (cx : X.card = t) : insert i X ∉ F := by
  intro hx
  apply ha
  refine kneser hw (P := fun Y => insert i Y ∈ F) ?_ sx sa cx ca hx
  intro U V su sv cu cv d hu
  by_contra out
  exact conflict U V su sv cu cv d hu (previous (fun m => iw (sv m)) (all V sv cv) out)

theorem disjoint_pair (ne : i ≠ j) (iw : i ∉ W) (jw : j ∉ W)
    {Y : Finset (Fin n)} (sx : X ⊆ W) (sy : Y ⊆ W) (d : Disjoint X Y) :
    Disjoint (insert i X) (insert j Y) :=
  disjoint_insert_left.mpr ⟨fun h => (mem_insert.mp h).elim ne (fun e => iw (sy e)),
    disjoint_insert_right.mpr ⟨fun e => jw (sx e),d⟩⟩

#print axioms orientation
end Erdos1020.Rigidity
