import Erdos1020General.RulePayments

/-! The fifteen whole-slice state matrices in certificate order. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def mon (p : List ℕ) (w : ℝ := 1) : LocalTerm := ⟨0,.plain p,w⟩
def fld (c : Charge) : LocalTerm := ⟨0,.field c,1⟩
def powTest (p : List ℕ) (w : ℝ := 1) : Plain := ⟨0,p,w⟩

def Book.extended (v : Book n m r) : Fin 20 → LocalTerm :=
  ![mon [],mon [1],mon [1,1],mon [1,1,1],mon [1,2],mon [2],mon [3],fld .U,fld .J,
    mon [] v.e,mon [] v.energy,mon [1] v.e,mon [1] v.energy,
    mon [2] v.e,mon [2] v.energy,mon [1,1] v.e,mon [1,1] v.energy,
    mon [1,1,1,1],mon [] (v.S 3),mon [] (v.S 4)]

def fourth : Fin 14 → LocalTerm :=
  ![mon [],mon [1],mon [1,1],mon [1,1,1],mon [1,1,1,1],mon [1,1,2],
    mon [1,2],mon [1,3],mon [2],mon [2,2],mon [3],mon [4],fld .U,fld .J]

def Book.support (v : Book n m r) : Fin 6 → Plain :=
  ![powTest [],powTest [1],powTest [2],powTest [1,1],powTest [] v.e,powTest [] v.energy]

def Book.stateTests (v : Book n m r) : List Sheet :=
  [v.localBlock .w .whole v.extended,v.localBlock .w .whole fourth,
   v.localBlock .v .whole v.extended,v.localBlock .v .whole fourth,
   v.localBlock .d .whole v.extended,v.localBlock .d .whole fourth,
   v.localBlock .h .whole v.extended,v.localBlock .h .whole fourth,
   v.localBlock .q .whole v.extended,v.localBlock .q .whole fourth,
   v.paidBlock .w .whole v.support,v.smallBlock .w .whole v.support,
   v.paidBlock .v .whole v.support,v.smallBlock .v .whole v.support,
   v.bottomBlock .whole v.support]

def Book.caps (v : Book n m r) : List ℝ := [v.capTest .w,v.capTest .v]

theorem Admissible.stateTests (h : Admissible u z) : ∀ a ∈ u.book.stateTests, a.holds := by
  obtain ⟨w0,w1⟩ := h.upperBlocks .w (Or.inl rfl) .whole u.book.support
  obtain ⟨v0,v1⟩ := h.upperBlocks .v (Or.inr rfl) .whole u.book.support
  simp only [Book.stateTests,List.forall_mem_cons,List.not_mem_nil,false_implies,h.localBlock,
    w0,w1,v0,v1,h.bottomBlock,true_and]
  exact fun _ => trivial

theorem Admissible.capTests (h : Admissible u z) : ∀ a ∈ u.book.caps, 0 ≤ a := by
  simp only [Book.caps,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨h.capTest .w (Or.inl rfl),h.capTest .v (Or.inr rfl),fun _ => trivial⟩

def stateRows (n m r : ℕ) (_z : Region) (v : Book n m r) : List ℝ :=
  v.caps ++ package v.stateTests

theorem sizes_state (n m r : ℕ) (z : Region) (v : Book n m r) :
    (stateRows n m r z v).length = 1682 := by
  rw [stateRows,List.length_append,package_size]
  change 2 + Certificate.extent [20,14,20,14,20,14,20,14,20,14,6,6,6,6,6] = 1682
  decide +kernel

#print axioms Admissible.stateTests
#print axioms Admissible.capTests
#print axioms sizes_state
end Erdos1020.Slice.Traces.Moments
