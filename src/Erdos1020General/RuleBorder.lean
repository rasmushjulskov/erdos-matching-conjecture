import Erdos1020General.RulePack

/-! All equality rows and all boundary matrices as consecutive certificate entries. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.equalities (v : Book n m r) := List.ofFn fun i => v.equation (tests i)

def Book.boundaryScalars (v : Book n m r) (z : Region) :=
  List.ofFn fun i => v.edge z true [] (capList i)

def Book.border (v : Book n m r) (z : Region) : List Sheet :=
  [⟨6,v.featureMatrix z false unpricedList⟩,
   ⟨2,v.capMatrix z false .gapSq extraList⟩,
   ⟨2,v.capMatrix z false .high extraList⟩,
   ⟨2,v.capMatrix z false .low extraList⟩,
   ⟨2,v.capMatrix z false .mix extraList⟩,
   ⟨3,v.featureMatrix z true pricedList⟩]

theorem Admissible.equalities (h : Admissible u z) : ∀ a ∈ u.book.equalities, a = 0 := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact h.equations i

theorem Admissible.boundary_scalars (h : Admissible u z) :
    ∀ a ∈ u.book.boundaryScalars z, 0 ≤ a := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact h.boundaries.2.2.2 i

theorem Admissible.border (h : Admissible u z) :
    ∀ a ∈ u.book.border z, a.holds := by
  simp only [Book.border,List.forall_mem_cons,List.not_mem_nil,false_implies]
  obtain ⟨a,b,c,_⟩ := h.boundaries
  exact ⟨a,b 0,b 1,b 2,b 3,c,fun _ => trivial⟩

def borderRows (n m r : ℕ) (z : Region) (v : Book n m r) : List ℝ :=
  v.splice.equalities ++ v.splice.boundaryScalars z ++ package (v.splice.border z)

theorem sizes_border (n m r : ℕ) (z : Region) (v : Book n m r) :
    (borderRows n m r z v).length = 49 := by
  rw [borderRows,List.length_append,List.length_append,Book.equalities,Book.boundaryScalars,
    List.length_ofFn,List.length_ofFn,package_size]
  change 6+4+Certificate.extent [6,2,2,2,2,3] = 49
  decide +kernel

theorem Admissible.border_rows (h : Admissible u z) {f : ℕ → ℝ}
    (align : Align f 0 (borderRows n m r z u.book)) :
    (∀ i : Fin 6, f i.val = 0) ∧ (∀ i < 4, 0 ≤ f (6+i)) ∧
    Certificate.Valid f 10 [6,2,2,2,2,3] := by
  rw [borderRows,h.splice] at align
  obtain ⟨ab,c⟩ := align.split
  obtain ⟨a,b⟩ := ab.split
  simp only [Book.equalities,Book.boundaryScalars,List.length_append,List.length_ofFn,zero_add] at a b c
  refine ⟨?_,?_,valid_pack h.border c⟩
  · intro i
    have e := a i.val (u.book.equation (tests i)) (by simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte])
    simpa only [zero_add,h.equations] using e
  intro i hi
  have e := b i (u.book.edge z true [] (capList ⟨i,hi⟩)) (by simp only [List.getElem?_ofFn,hi,↓reduceDIte])
  rw [e]
  exact h.boundaries.2.2.2 ⟨i,hi⟩

#print axioms Admissible.border
#print axioms sizes_border
#print axioms Admissible.border_rows
end Erdos1020.Slice.Traces.Moments
