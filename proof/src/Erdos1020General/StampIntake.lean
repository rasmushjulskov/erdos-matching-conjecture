import Erdos1020General.StampJob

/-! Combine sign proofs received out of order. An index can discharge
only its concrete statement. Repeating an index gives no extra credit. -/
namespace Erdos1020.Stamp.Dispatch
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad

def Signed (l : Atlas.Layouts) (q : Queue) (indexes : List ℕ) : Prop :=
  ∀ i ∈ indexes, Sign l q i

def Left (l : Atlas.Layouts) (q : Queue) (indexes : List ℕ) : Prop :=
  ∀ i, i < length → i ∉ indexes → Sign l q i

variable {l : Atlas.Layouts} {q : Queue} {is js : List ℕ} {a b k : ℕ}

theorem Signed.single (s : Sign l q k) : Signed l q [k] := by
  intro i hi
  have e := List.mem_singleton.mp hi
  subst i
  exact @s

theorem Signed.append (s : Signed l q is) (t : Signed l q js) :
    Signed l q (is ++ js) := by
  intro i hi m r hm hr e
  rcases List.mem_append.mp hi with h | h
  · exact s i h hm hr e
  · exact t i h hm hr e

theorem Signed.all (s : Signed l q is) (t : Left l q is) : All l q := by
  intro i hi m r hm hr e
  by_cases h : i ∈ is
  · exact s i h hm hr e
  · exact t i hi h hm hr e

theorem Batch.signed (s : Batch l q a b) : Signed l q (List.range' a (b-a)) := by
  intro i hi m r hm hr e
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
  rw [one_mul] at e ⊢
  exact s _ (Nat.le_add_right _ _) (by omega) hm hr e

theorem Signed.finish (s : Signed l q is) (p : Batch l q 0 a)
    (t : ∀ i, a ≤ i → i < length → i ∉ is → Sign l q i) : All l q := by
  intro i hi m r hm hr e
  by_cases h : i < a
  · exact p i (Nat.zero_le _) h hm hr e
  by_cases h' : i ∈ is
  · exact s i h' hm hr e
  · exact t i (Nat.le_of_not_lt h) hi h' hm hr e

#print axioms Signed.single
#print axioms Signed.append
#print axioms Signed.all
#print axioms Batch.signed
#print axioms Signed.finish
end Erdos1020.Stamp.Dispatch
