import Erdos1020General.Definitions
import Mathlib.Logic.Equiv.Fintype

/-! A rank reduction by assigning one distinct deleted label to each row.
The selectors may be arbitrary intersecting families. In particular a
selector can be membership of a fixed label already in the ground set. -/

namespace Erdos1020.Selector
open Finset
variable {ι V : Type*}

/-- An unrestricted row may receive any role. Other rows need a witness
in the intersecting family of an allowed role. -/
def accepts (A B : ι → Finset V → Prop) (x : Finset V) : Prop :=
  (∀ i, A i x) ∨ ∃ i, B i x ∧ A i x

theorem assignment [Finite ι] (A B : ι → Finset V → Prop)
    (inter : ∀ i x y, B i x → B i y → ¬ Disjoint x y)
    (X : ι → Finset V) (free : Pairwise fun i j => Disjoint (X i) (X j))
    (ok : ∀ i, accepts A B (X i)) :
    ∃ σ : Equiv.Perm ι, ∀ i, A (σ i) (X i) := by
  classical
  let R := { i : ι // ¬ ∀ j, A j (X i) }
  have witness : ∀ i : R, ∃ j, B j (X i) ∧ A j (X i) :=
    fun i => (ok i).resolve_left i.property
  choose f hf using witness
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    by_contra ne
    apply inter (f j) (X i) (X j) _ (hf j).1 (free ne)
    rw [← h]
    exact (hf i).1
  obtain ⟨σ, ext⟩ := Equiv.Perm.exists_extending_pair
    (fun i : R => i.val) f Subtype.val_injective inj
  refine ⟨σ, fun i => ?_⟩
  by_cases h : ∀ j, A j (X i)
  · exact h _
  · let t : R := ⟨i, h⟩
    change A (σ t.val) (X t.val)
    rw [ext t]
    exact (hf t).2

variable [DecidableEq V]

/-- Adding an ordinary point preserves acceptance if it preserves both
the role tests and the selector tests. -/
theorem insertion (G H B : ι → Finset V → Prop) (x : Finset V) (v : V)
    (allows : ∀ i, H i x → G i (insert v x))
    (stays : ∀ i, B i x → B i (insert v x))
    (hx : accepts H B x) : accepts G B (insert v x) := by
  rcases hx with h | ⟨i, hb, ha⟩
  · exact Or.inl fun i => allows i (h i)
  · exact Or.inr ⟨i, stays i hb, allows i ha⟩

variable {k : ℕ}

open scoped Classical in
noncomputable def projection (F U : Finset (Finset V)) (c : Fin k ↪ V)
    (B : Fin k → Finset V → Prop) : Finset (Finset V) :=
  U.filter fun x => (∀ i, c i ∉ x) ∧ accepts (fun i a => insert (c i) a ∈ F) B x

/-- Any matching in the projection lifts to a matching in the original family. -/
theorem lift_matching (F U : Finset (Finset V)) (c : Fin k ↪ V)
    (B : Fin k → Finset V → Prop)
    (inter : ∀ i x y, B i x → B i y → ¬ Disjoint x y)
    (h : (projection F U c B).HasHypergraphMatching k) :
    F.HasHypergraphMatching k := by
  classical
  obtain ⟨M, sub, card, disj⟩ := h
  let e : Fin k ≃ M := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let X : Fin k → Finset V := fun i => (e i).val
  have info : ∀ i, (∀ j, c j ∉ X i) ∧
      accepts (fun j a => insert (c j) a ∈ F) B (X i) :=
    fun i => (mem_filter.mp (sub (e i).property)).2
  have free : Pairwise fun i j => Disjoint (X i) (X j) := by
    intro i j ne
    exact disj (e i).property (e j).property fun h => ne (e.injective (Subtype.ext h))
  obtain ⟨σ, good⟩ := assignment (fun j a => insert (c j) a ∈ F) B inter X free
    (fun i => (info i).2)
  let Y : Fin k → Finset V := fun i => insert (c (σ i)) (X i)
  have pair : Pairwise fun i j => Disjoint (Y i) (Y j) := by
    intro i j ne
    refine disjoint_insert_left.mpr ⟨?_, disjoint_insert_right.mpr ⟨(info i).1 _, free ne⟩⟩
    change c (σ i) ∉ insert (c (σ j)) (X j)
    simp only [mem_insert, not_or]
    exact ⟨fun h => ne (σ.injective (c.injective h)), (info j).1 _⟩
  have inj : Function.Injective Y := by
    intro i j h
    by_contra ne
    have mem : c (σ i) ∈ Y i := mem_insert_self _ _
    exact disjoint_left.mp (pair ne) mem (h ▸ mem)
  refine ⟨univ.image Y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact good i
  · rw [card_image_of_injective _ inj]
    simp
  · intro x hx y hy ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact pair fun h => ne (congrArg Y h)

/-- The deleted labels must be distinct. The selectors can be any existing labels. -/
theorem projected_free (F U : Finset (Finset V)) (c : Fin k ↪ V) (z : Fin k → V)
    (free : ¬ F.HasHypergraphMatching k) :
    ¬ (projection F U c (fun i a => z i ∈ a)).HasHypergraphMatching k := by
  intro h
  apply free
  apply lift_matching F U c (fun i a => z i ∈ a) _ h
  intro i x y a b d
  exact disjoint_left.mp d a b

#print axioms assignment
#print axioms insertion
#print axioms lift_matching
#print axioms projected_free

end Erdos1020.Selector
