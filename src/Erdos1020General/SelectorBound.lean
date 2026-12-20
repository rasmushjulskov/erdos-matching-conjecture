import Erdos1020General.LastShift
import Erdos1020General.Selector

/-! A chord bound for the unshifted selector. The roles have the same
distinguished point. The intersecting witnesses may overlap. -/

namespace Erdos1020
open Finset Twin

namespace LastShift
variable {q k d : ℕ}

theorem chord (hk : 1 ≤ k) (pop : q = k*(d+1)-1) (ls : LSStatement k (d+1))
    (F : Family (q+1)) (u : ∀ X ∈ F, X.card = d+1)
    (free : ¬ F.HasHypergraphMatching k) (ins : Insertion F (Fin.last q)) :
    (part F false).card * star q (k-1) d + (part F true).card * (q-(k-1)).choose (d+1) ≤
      q.choose (d+1) * star q (k-1) d := by
  obtain ⟨G,sh,v,safe,size⟩ := shift q k (d+1) F u free ins
  rw [← size false,← size true]
  have sub := first_link hk sh v safe
  subst q
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) _)
    (ls _ (part_shifted sh false) (delete_uniform v))

#print axioms chord
end LastShift

namespace Selector
variable {q k d : ℕ}

abbrev Roles (q k : ℕ) := Fin k → Finset (Fin (q+1)) → Prop

def CrossDependent (d : ℕ) (A : Roles q k) : Prop :=
  ∀ X : Fin k → Finset (Fin (q+1)), (∀ i, (X i).card = d+1 ∧ A i (X i)) →
    (Pairwise fun i j => Disjoint (X i) (X j)) → False

def Inserts (A : Roles q k) : Prop :=
  ∀ i Y, A i Y → Fin.last q ∈ Y → ∀ a, a ∉ Y → A i (insert a (Y.erase (Fin.last q)))

open scoped Classical in
noncomputable def selected (d : ℕ) (A B : Roles q k) : Family (q+1) :=
  (layer (q+1) (d+1)).filter (accepts A B)

theorem mem_selected {A B : Roles q k} {Y : Finset (Fin (q+1))} :
    Y ∈ selected d A B ↔ Y.card = d+1 ∧ accepts A B Y := by
  classical
  simp [selected]

theorem selected_free {A B : Roles q k} (cross : CrossDependent d A)
    (inter : ∀ i X Y, B i X → B i Y → ¬ Disjoint X Y) :
    ¬ (selected d A B).HasHypergraphMatching k := by
  classical
  rintro ⟨M,sub,num,pair⟩
  let e : Fin k ≃ M := (Fintype.equivFinOfCardEq (by simpa using num)).symm
  let X : Fin k → Finset (Fin (q+1)) := fun i => (e i).val
  have info (i) : (X i).card = d+1 ∧ accepts A B (X i) :=
    mem_selected.mp (sub (e i).property)
  have dis : Pairwise fun i j => Disjoint (X i) (X j) := by
    intro i j ne
    exact pair (e i).property (e j).property (fun h => ne (e.injective (Subtype.ext h)))
  obtain ⟨σ,good⟩ := assignment A B inter X dis (fun i => (info i).2)
  apply cross (fun i => X (σ.symm i))
  · intro i
    exact ⟨(info _).1,by simpa using good (σ.symm i)⟩
  intro i j ne
  exact dis (fun h => ne (σ.symm.injective h))

theorem selected_insertion {A B : Roles q k} (ins : Inserts A) (keep : Inserts B) :
    LastShift.Insertion (selected d A B) (Fin.last q) := by
  intro X hx hz a off
  obtain ⟨num,test⟩ := mem_selected.mp hx
  refine mem_selected.mpr ⟨?_,?_⟩
  · rw [card_insert_of_notMem (fun m => off (mem_of_mem_erase m)),card_erase_add_one hz,num]
  rcases test with all | ⟨i,bi,ai⟩
  · exact .inl (fun i => ins i X (all i) hz a off)
  exact .inr ⟨i,keep i X bi hz a off,ins i X ai hz a off⟩

/-- Each selector consists of all rows meeting one particular ordinary label. -/
def site (z : Fin k → Fin q) : Roles q k := fun i X => (z i).castSucc ∈ X

theorem site_inserts (z : Fin k → Fin q) : Inserts (site z) := by
  intro i Y hy _ a _
  exact mem_insert_of_mem (mem_erase.mpr ⟨(Fin.castSucc_lt_last (z i)).ne,hy⟩)

theorem site_chord (hk : 1 ≤ k) (pop : q = k*(d+1)-1) (ls : LSStatement k (d+1))
    {A : Roles q k} (cross : CrossDependent d A) (ins : Inserts A) (z : Fin k → Fin q) :
    (part (selected d A (site z)) false).card * star q (k-1) d +
    (part (selected d A (site z)) true).card * (q-(k-1)).choose (d+1) ≤
      q.choose (d+1) * star q (k-1) d := by
  apply LastShift.chord hk pop ls _ (fun _ m => (mem_selected.mp m).1)
  · apply selected_free cross
    exact fun i X Y hx hy dis => disjoint_left.mp dis hx hy
  exact selected_insertion ins (site_inserts z)

#print axioms selected_free
#print axioms selected_insertion
#print axioms site_chord
end Selector
end Erdos1020
