import Erdos1020General.RuleMarked

/-! All equations, scalar signs and positive semidefinite inequalities in the stored order. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate

def Book.panel (v : Book n m r) (z : Region) :=
  if marked z then ((v.core z).add (v.markedPanel z)).add (v.margins z)
  else (v.core z).add (v.margins z)

def Book.rows (v : Book n m r) (z : Region) := (v.splice.panel z).rows v.splice.equalities

theorem panelFits (v : Book n m r) (z : Region) :
    (v.panel z).fits (singles (m+1) z) (common ++ if marked z then more else []) := by
  rw [Book.panel,singles]
  split
  · exact ((coreFits v z).add (markedFits v z)).add (margins_fit v z)
  exact (coreFits v z).add (margins_fit v z)

theorem extent_append (a b : List ℕ) :
    extent (a ++ b) = extent a + extent b := by
  induction a with
  | nil => simp [extent]
  | cons j a e => rw [List.cons_append,extent,extent,e,add_assoc]

theorem rowCount (v : Book n m r) (z : Region) :
    (v.rows z).length = height (m+1) z := by
  rw [Book.rows,Panel.length (panelFits _ _),eqs_length,Moments.rows,shapes,
    extent_append (List.replicate _ 1),extent_ones,add_assoc]

theorem Admissible.panel (h : Admissible u z) : (u.book.panel z).holds := by
  rw [Book.panel]
  split
  · exact (h.core.add (h.markedPanel ‹_›)).add h.margins
  exact h.core.add h.margins

theorem Admissible.feasible (h : Admissible u z)
    {w : Fin (height (m+1) z) → ℝ} (align : Align (readAt w) 0 (u.book.rows z)) :
    Feasible 6 (shapes (m+1) z) w := by
  rw [Book.rows,h.splice] at align
  exact Panel.feasible (panelFits u.book z) h.panel (eqs_length _) h.equalities align

def Formula (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ u : Setup ((m+1)*r-1) m r, Admissible u z →
    Align (readAt (scores a (assignment u z))) 0 (u.book.rows z)

theorem Formula.laws {a : ArrayAt m z} (h : Formula m r z a) : RowLaws m r z a :=
  fun u hu => hu.feasible (h u hu)

theorem Formula.signed {a : ArrayAt m z} (h : Formula m r z a) (d : SignData m r z a) :
    Signed z (m+1) r := ⟨a,h.laws,⟨d⟩⟩

theorem Formula.impossible {a : ArrayAt m z} (h : Formula m r z a) (d : SignData m r z a)
    {u : Setup ((m+1)*r-1) m r} (t : Admissible u z) : False :=
  d.refute h.laws t

#print axioms panelFits
#print axioms rowCount
#print axioms Admissible.panel
#print axioms Admissible.feasible
#print axioms Formula.laws
#print axioms Formula.signed
#print axioms Formula.impossible
end Erdos1020.Slice.Traces.Moments
