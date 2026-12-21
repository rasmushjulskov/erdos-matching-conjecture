import Erdos1020General.CodeWithin

/-! Relate sets of checked products to the four stored column orders. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

namespace Basis
variable {D : Basis} {u : Column} {xs : List Column} {b : ℕ}

def total : List ℕ → ℕ
  | [] => 0
  | i::t => 2^i ||| total t

theorem bit_total (l : List ℕ) (i : ℕ) :
    (total l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [total]
  | cons j l ih =>
    rw [total,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      ih,List.mem_cons,eq_comm (a := j)]

def Enumerates (D : Basis) (b : ℕ) (xs : List Column) :=
  ∀ ⦃u : Column⦄, D.Has b u → ∃ w ∈ xs, u.Perm w

theorem enumerates (l : List ℕ) (size : total l = b) (cells : l.map D.col = xs) :
    D.Enumerates b xs := by
  intro u h
  rw [← size] at h
  obtain ⟨i,p,g⟩ := h
  rw [← cells]
  exact ⟨D.col i,List.mem_map_of_mem ((bit_total _ _).mp p),g⟩

theorem Enumerates.below {a : ℕ} (p : D.Enumerates b xs) (e : a &&& b = a) :
    D.Enumerates a xs := fun _ h => p (h.weaken e)

/-- Used only with concrete indices. The equality test checks the full list
of factors including all repetitions. -/
theorem merge (D : Basis) (i j k : ℕ)
    (h : decide ((D.col i ++ D.col j).Perm (D.col k)) = true) :
    D.Times (2^i) (2^j) (2^k) := Times.pair (of_decide_eq_true h)

end Basis

def basicMask : ℕ := 2^602-1
def markedMask : ℕ := 2^1891-1

theorem mask_extension : basicMask &&& markedMask = basicMask := by decide +kernel

/-- All expansions in the group have the claimed values and support. -/
def Scanned (D : Basis) (b : ℕ) (ts : List (Term Entry)) :=
  ∀ x ∈ ts, Within D outer x b

namespace Scanned
variable {D : Basis} {a b : ℕ} {l t : List (Term Entry)}

theorem nil (D : Basis) (a : ℕ) : Scanned D a [] := by simp [Scanned]

theorem cons (D : Basis) (b a : ℕ) (x : Term Entry) (t : List (Term Entry))
    (h : Within D outer x a) (e : a &&& b = a) (g : Scanned D b t) :
    Scanned D b (x::t) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|u
  · exact h.widen e
  exact g _ u

theorem append (h : Scanned D b l) (g : Scanned D b t) :
    Scanned D b (l++t) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (g x)

end Scanned

#print axioms Basis.bit_total
#print axioms Basis.enumerates
#print axioms Basis.merge
#print axioms mask_extension
#print axioms Scanned.cons
end Erdos1020.Slice.Traces.Moments.Code
