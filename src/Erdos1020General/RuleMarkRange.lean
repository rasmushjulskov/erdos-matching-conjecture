import Erdos1020General.RuleMarkForms

/-! Interval and quadratic signs for the mark mean and the two separating coefficients. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.cutChecks (v : Book n m r) (z : Region) (w : ℝ) :=
  [w-v.meanTail,v.ceilingSharp-w,(w-bottomMark n m r z)*(topCap n m r z-w)]

def Book.markScalars (v : Book n m r) (z : Region) :=
  [v.q,v.q-v.sep,v.sep-v.cut] ++
  v.cutChecks z v.q ++ v.cutChecks z v.sep ++ v.cutChecks z v.cut ++
  [v.vm,v.va,v.quad v.ceilingSharp,v.quad (topCap n m r z),
    (topCap n m r z-v.q)*(v.q-bottomMark n m r z)-v.vm/markScale n m r]

theorem Admissible.cutChecks (h : Admissible u z) {w : ℝ}
    (l : u.book.meanTail ≤ w) (t : w ≤ u.book.q) :
    ∀ x ∈ u.book.cutChecks z w, 0 ≤ x := by
  obtain ⟨_,a,_,_,_,b⟩ := h.ordering
  simp only [Book.cutChecks,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨sub_nonneg.mpr l,sub_nonneg.mpr (t.trans b),
    mul_nonneg (sub_nonneg.mpr (a.trans l)) (sub_nonneg.mpr ((t.trans b).trans h.upperCap)),
    fun _ => trivial⟩

theorem Admissible.markScalars (h : Admissible u z) : ∀ x ∈ u.book.markScalars z, 0 ≤ x := by
  obtain ⟨v,_,a,b,c,_⟩ := h.ordering
  simp only [Book.markScalars,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies]
  exact ⟨⟨⟨⟨⟨v,sub_nonneg.mpr c,sub_nonneg.mpr b,fun _ => trivial⟩,
    h.cutChecks ((a.trans b).trans c) le_rfl⟩,h.cutChecks (a.trans b) c⟩,
    h.cutChecks a (b.trans c)⟩,h.split.1,h.split.2.1,h.quad le_rfl,h.quad h.upperCap,
    sub_nonneg.mpr h.mean_bound,fun _ => trivial⟩

def Book.markPanel (v : Book n m r) (z : Region) : Panel := ⟨v.markScalars z,v.markTests z⟩

theorem Admissible.markPanel (h : Admissible u z) : (u.book.markPanel z).holds :=
  ⟨h.markScalars,h.markTests⟩

def markRows (n m r : ℕ) (z : Region) (v : Book n m r) :=
  (v.markPanel z).rows []

theorem markFits (v : Book n m r) (z : Region) :
    (v.markPanel z).fits 17 [4,3,3,3,3,2,2,2,4,3,3,3] := ⟨rfl,rfl⟩

theorem markCount (n m r : ℕ) (z : Region) (v : Book n m r) :
    (markRows n m r z v).length = 88 := by
  rw [markRows,Panel.length (markFits _ _)]
  decide +kernel

#print axioms Admissible.markPanel
#print axioms markFits
#print axioms markCount
end Erdos1020.Slice.Traces.Moments
