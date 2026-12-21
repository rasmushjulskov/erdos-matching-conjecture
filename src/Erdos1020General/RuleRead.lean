import Erdos1020General.RuleMixed

/-! Identify the mixed terms used by insertion with entries from the twelve directions. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def lowerId : List ℕ → Fin 12
  | [1] => 5
  | [2] => 10
  | [1,1] => 6
  | _ => 4

def upperId : ℕ → Fin 12
  | 1 => 7
  | 2 => 8
  | 3 => 9
  | _ => 3

def paired (p : List ℕ) (j : ℕ) :=
  code (lowerId p) = (.hit,p) ∧ code (upperId j) = (.tested,[j])

instance (p : List ℕ) (j : ℕ) : Decidable (paired p j) := by
  unfold paired; infer_instance

def Book.recover (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  if p=[] then
    (upWeight m r * v.field .p .J [j] - v.field .t .J [j]) / lowWeight (m+1) r
  else if paired p j then
    (upWeight m r * v.hitCov p j - v.move (lowerId p) (upperId j)) / lowWeight (m+1) r
  else v.kernel p j

def Book.splice (v : Book n m r) : Book n m r := ⟨v.get,v.recover⟩

theorem Admissible.recover (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.recover p j = u.book.kernel p j := by
  rw [Book.recover]
  split
  · subst p
    exact (mixed_nil u j).symm
  split
  · rename_i v
    exact (h.mixed_joint p j _ _ v.1 v.2).symm
  rfl

theorem Admissible.splice (h : Admissible u z) : u.book.splice = u.book := by
  rw [Book.splice,show u.book.recover = u.book.kernel from funext fun p =>
    funext fun j => h.recover p j]

def calls (p : List ℕ) (j : ℕ) :=
  (divide p).all fun a =>
    decide (a.1 = [] ∨ (j=0 ∧ a.2=[]) ∨ paired a.1 (j+a.2.sum))

def checkedDifference (p : List ℕ) (i j : ℕ) :=
  if j = 0 then calls p i else calls (i::p) j && calls (j::p) i

theorem priced_calls :
    (∀ i : Fin 6, calls (tests i) 0 = true) ∧
    (∀ i j : Fin 3,
      let a := pricedList i
      let b := pricedList j
      let p := a.2++b.2
      let x := a.1.toNat+b.1.toNat
      checkedDifference p (1+x) 0 = true ∧ (x=2 → checkedDifference p 2 1 = true)) ∧
    checkedDifference [] 1 0 = true ∧ checkedDifference [] 2 0 = true ∧
    checkedDifference [] 3 0 = true ∧ checkedDifference [] 2 1 = true := by
  decide +kernel

theorem missing_direction : calls [1,1,1] 1 = false ∧ calls [] 4 = true := by
  decide +kernel

#print axioms Admissible.recover
#print axioms Admissible.splice
#print axioms priced_calls
#print axioms missing_direction
end Erdos1020.Slice.Traces.Moments
