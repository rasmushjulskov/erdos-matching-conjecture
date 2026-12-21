import Erdos1020General.RulePanel

/-! Explicit indices of the extra sign pairs in the two wide column orders. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate

def priority (a : Bool) : List ℕ :=
  [3,4,11,12,13,24,25,26,45,46] ++
    if a then 172 :: List.range' 180 54 else List.range' 52 55

theorem priority_size (a : Bool) : (priority a).length = 65 := by
  cases a <;> decide +kernel

theorem priority_valid (z : Region) : ∀ i ∈ priority (marked z), i < width z := by
  unfold width
  cases marked z <;> decide +kernel

def Book.column (v : Book n m r) (z : Region) (i : ℕ) :=
  ((rowAt (order (m+1) z) i).map v.get).prod

def Book.signPair (v : Book n m r) (z : Region) (i : ℕ) :=
  let q := feeAt (fees (m+1) r z) i
  [q - v.column z i,q + v.column z i]

def Book.extra (v : Book n m r) (z : Region) :=
  (priority (marked z)).flatMap (v.signPair z)

def Book.margins (v : Book n m r) (z : Region) : Panel :=
  if m+1 ≤ 4 then blank else ⟨v.extra z,[]⟩

theorem pairs_size (v : Book n m r) (z : Region) (l : List ℕ) :
    (l.flatMap (v.signPair z)).length = 2*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 2 + 2*l.length = 2*(l.length+1)
    omega

theorem margins_fit (v : Book n m r) (z : Region) :
    (v.margins z).fits (if m+1 ≤ 4 then 0 else 130) [] := by
  rw [Book.margins]
  split
  · exact ⟨rfl,rfl⟩
  refine ⟨?_,rfl⟩
  change (v.extra z).length = 130
  rw [Book.extra,pairs_size,priority_size]

theorem Admissible.signPair (h : Admissible u z) (i : ℕ) (hi : i < width z) :
    ∀ x ∈ u.book.signPair z i, 0 ≤ x := by
  have a : |u.book.column z i| ≤ feeAt (fees (m+1) r z) i :=
    absolute h.toMeets ⟨i,hi⟩
  obtain ⟨d,e⟩ := abs_le.mp a
  simp only [Book.signPair,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨sub_nonneg.mpr e,by linarith only [d],fun _ => trivial⟩

theorem Admissible.margins (h : Admissible u z) : (u.book.margins z).holds := by
  rw [Book.margins]
  split
  · exact blank_holds
  refine ⟨?_,by simp⟩
  intro x hx
  obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp hx
  exact h.signPair i (priority_valid _ i hi) x e

def unmarkedRows (n m r : ℕ) (z : Region) (v : Book n m r) :=
  ((v.splice.core z).add (v.margins z)).rows v.splice.equalities

theorem Admissible.unmarked (h : Admissible u z) (hz : marked z = false)
    {w : Fin (height (m+1) z) → ℝ}
    (align : Align (readAt w) 0 (unmarkedRows n m r z u.book)) :
    Feasible 6 (shapes (m+1) z) w := by
  rw [unmarkedRows,h.splice] at align
  have e := Panel.feasible ((coreFits u.book z).add (margins_fit u.book z))
    (h.core.add h.margins) (eqs_length _) h.equalities align
  simpa only [shapes,singles,hz,Bool.false_eq_true,↓reduceIte] using e

def ArraysAligned (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ u : Setup ((m+1)*r-1) m r, Admissible u z →
    Align (readAt (scores a (assignment u z))) 0 (unmarkedRows _ m r z u.book)

theorem unmarked_laws {a : ArrayAt m z} (hz : marked z = false)
    (h : ArraysAligned m r z a) : RowLaws m r z a :=
  fun u hu => hu.unmarked hz (h u hu)

#print axioms priority_valid
#print axioms margins_fit
#print axioms Admissible.signPair
#print axioms Admissible.margins
#print axioms unmarked_laws
end Erdos1020.Slice.Traces.Moments
