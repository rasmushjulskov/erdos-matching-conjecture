import Erdos1020General.RuleRange

/-! Collect scalar signs before lower triangles, in the order used by the sign test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate

structure Panel where
  scalars : List ℝ
  blocks : List Sheet

def Panel.fits (p : Panel) (k : ℕ) (ds : List ℕ) :=
  p.scalars.length = k ∧ p.blocks.map Sheet.dim = ds

def Panel.holds (p : Panel) :=
  (∀ a ∈ p.scalars, 0 ≤ a) ∧ (∀ t ∈ p.blocks, t.holds)

def Panel.add (p q : Panel) : Panel := ⟨p.scalars ++ q.scalars,p.blocks ++ q.blocks⟩

def blank : Panel := ⟨[],[]⟩

variable {p q : Panel} {k d : ℕ} {ds es : List ℕ}

theorem Panel.fits.add (a : p.fits k ds) (b : q.fits d es) :
    (p.add q).fits (k+d) (ds++es) := by
  simp only [Panel.fits,Panel.add,List.length_append,List.map_append,a.1,a.2,b.1,b.2,and_self]

theorem Panel.holds.add (a : p.holds) (b : q.holds) : (p.add q).holds := by
  simp only [Panel.holds,Panel.add,List.forall_mem_append]
  exact ⟨⟨a.1,b.1⟩,a.2,b.2⟩

theorem blank_holds : blank.holds := by simp [blank,Panel.holds]

def Panel.rows (p : Panel) (eqs : List ℝ) := eqs ++ p.scalars ++ package p.blocks

theorem Panel.length (a : p.fits k ds) (eqs : List ℝ) :
    (p.rows eqs).length = eqs.length + k + Certificate.extent ds := by
  rw [rows,List.length_append,List.length_append,a.1,package_size,a.2]

theorem extent_ones (k : ℕ) : Certificate.extent (List.replicate k 1) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,Certificate.extent,ih,show Certificate.tri 1 = 1 by decide,add_comm]

theorem Panel.feasible (a : p.fits k ds) (b : p.holds)
    {eqs : List ℝ} (l : eqs.length = 6) (e : ∀ x ∈ eqs, x = 0)
    {v : Fin d → ℝ} (align : Align (readAt v) 0 (p.rows eqs)) :
    Feasible 6 (List.replicate k 1 ++ ds) v := by
  rw [Panel.rows] at align
  obtain ⟨pre,blocks⟩ := align.split
  obtain ⟨first,singles⟩ := pre.split
  simp only [List.length_append,l,a.1,zero_add] at first singles blocks
  rw [Feasible,valid_append,extent_ones,scalar_valid]
  refine ⟨?_,?_,a.2 ▸ valid_pack b.2 blocks⟩
  · intro i
    have t : i.val < eqs.length := by rw [l]; exact i.isLt
    have y := first i.val _ (List.getElem?_eq_getElem t)
    simpa only [zero_add,e _ (List.getElem_mem _)] using y
  intro i hi
  have t : i < p.scalars.length := by rw [a.1]; exact hi
  rw [singles _ _ (List.getElem?_eq_getElem t)]
  exact b.1 _ (List.getElem_mem _)

def Book.core (v : Book n m r) (z : Region) : Panel :=
  ⟨v.baseScalars ++ v.caps ++ v.boundaryScalars z ++ [v.cliqueScalar],
   v.baseTests ++ v.jointTests ++ v.stateTests ++ v.border z ++ v.powerTests ++ v.boxTests z⟩

theorem coreFits (v : Book n m r) (z : Region) : (v.core z).fits 10 common := ⟨rfl,rfl⟩

theorem Admissible.core (h : Admissible u z) : (u.book.core z).holds := by
  simp only [Panel.holds,Book.core,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨⟨⟨⟨h.baseScalars,h.capTests⟩,h.boundary_scalars⟩,h.estimates.2⟩,
    ⟨⟨⟨⟨h.baseTests,h.jointTests⟩,h.stateTests⟩,h.border⟩,h.powerTests⟩,h.boxTests⟩

def coreRows (n m r : ℕ) (z : Region) (v : Book n m r) :=
  (v.splice.core z).rows v.splice.equalities

theorem eqs_length (v : Book n m r) : v.equalities.length = 6 := by
  rw [Book.equalities,List.length_ofFn]

theorem coreCount (n m r : ℕ) (z : Region) (v : Book n m r) :
    (coreRows n m r z v).length = 2062 := by
  rw [coreRows,Panel.length (coreFits _ _),eqs_length]
  decide +kernel

theorem Admissible.core_valid (h : Admissible u z) {w : Fin d → ℝ}
    (align : Align (readAt w) 0 (coreRows n m r z u.book)) :
    Feasible 6 (List.replicate 10 1 ++ common) w := by
  rw [coreRows,h.splice] at align
  exact Panel.feasible (coreFits _ _) h.core (eqs_length _) h.equalities align

#print axioms Panel.feasible
#print axioms coreFits
#print axioms Admissible.core
#print axioms coreCount
#print axioms Admissible.core_valid
end Erdos1020.Slice.Traces.Moments
