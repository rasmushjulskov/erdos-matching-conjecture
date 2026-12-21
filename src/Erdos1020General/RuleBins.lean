import Erdos1020General.RuleStates

/-! The tests on zero, one and several marked labels. Lower tests select the smaller row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.q (v : Book n m r) := v.mark 1 / ((m:ℝ) * kap n r)

def Book.traceList (v : Book n m r) : Fin 14 → LocalTerm :=
  ![mon [],mon [] v.q,mon [] (v.q^2),mon [] v.e,mon [] v.energy,mon [] (v.mark 2),
    mon [] (v.get .z0),mon [] (v.get .z1),mon [1],mon [1] v.q,mon [2],mon [1,1],fld .U,fld .J]

def Book.markList (v : Book n m r) : Fin 18 → LocalTerm :=
  ![mon [],mon [] v.q,mon [] (v.q^2),mon [] v.e,mon [] v.energy,mon [] (v.mark 2),
    mon [] (v.get .z0),mon [] (v.get .z1),mon [1],mon [1] v.q,mon [2],mon [1,1],fld .U,fld .J,
    ⟨1,.plain [],v.q⟩,⟨1,.plain [],1⟩,⟨2,.plain [],1⟩,⟨1,.plain [1],1⟩]

def Book.tracePay (v : Book n m r) : Fin 7 → Plain :=
  ![powTest [],powTest [] v.q,powTest [] v.e,powTest [] v.energy,
    powTest [] (v.get .z0),powTest [] (v.get .z1),powTest [1]]

def Book.markPay (v : Book n m r) : Fin 8 → Plain :=
  ![powTest [],powTest [] v.q,powTest [] v.e,powTest [] v.energy,
    powTest [] (v.get .z0),powTest [] (v.get .z1),powTest [1],⟨1,[],1⟩]

def onlyOne : Fin 1 → Plain := ![powTest []]

def Book.traceScalars (v : Book n m r) : List ℝ :=
  [(v.paidBlock .w .other onlyOne).cell (0 : Fin 1) (0 : Fin 1),
   (v.paidBlock .v .other onlyOne).cell (0 : Fin 1) (0 : Fin 1),
   (v.bottomBlock .other onlyOne).cell (0 : Fin 1) (0 : Fin 1)]

def Book.traceTests (v : Book n m r) : List Sheet :=
  [v.localBlock .w (.fixed 0) v.traceList,v.paidBlock .w (.fixed 0) v.tracePay,
   v.localBlock .w (.fixed 1) v.markList,v.paidBlock .w (.fixed 1) v.markPay,
   v.localBlock .w .other v.traceList,
   v.localBlock .v (.fixed 0) v.traceList,v.paidBlock .v (.fixed 0) v.tracePay,
   v.localBlock .v (.fixed 1) v.markList,v.paidBlock .v (.fixed 1) v.markPay,
   v.localBlock .v .other v.traceList,
   v.localBlock .d (.fixed 0) v.traceList,v.localBlock .d (.fixed 1) v.markList,
   v.localBlock .d .other v.traceList,
   v.localBlock .h (.fixed 0) v.traceList,v.bottomBlock (.fixed 0) v.tracePay,
   v.localBlock .h (.fixed 1) v.markList,v.bottomBlock (.fixed 1) v.markPay,
   v.localBlock .h .other v.traceList,
   v.localBlock .q (.fixed 0) v.traceList,v.localBlock .q (.fixed 1) v.markList,
   v.localBlock .q .other v.traceList]

theorem scalar_entry {f : Fin 1 → Fin 1 → ℝ} (h : Positive f) : 0 ≤ f 0 0 := by
  simpa [form] using h (fun _ => 1)

theorem Admissible.traceScalars (h : Admissible u z) : ∀ a ∈ u.book.traceScalars, 0 ≤ a := by
  simp only [Book.traceScalars,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨scalar_entry (h.upperBlocks .w (Or.inl rfl) .other onlyOne).1,
    scalar_entry (h.upperBlocks .v (Or.inr rfl) .other onlyOne).1,
    scalar_entry (h.bottomBlock .other onlyOne),fun _ => trivial⟩

theorem Admissible.traceTests (h : Admissible u z) : ∀ a ∈ u.book.traceTests, a.holds := by
  have p {d : ℕ} (t : Zone) (F : Fin d → Plain) :=
    (h.upperBlocks .w (Or.inl rfl) t F).1
  have q {d : ℕ} (t : Zone) (F : Fin d → Plain) :=
    (h.upperBlocks .v (Or.inr rfl) t F).1
  simp only [Book.traceTests,List.forall_mem_cons,List.not_mem_nil,false_implies,
    h.localBlock,p,q,h.bottomBlock,true_and]
  exact fun _ => trivial

def traceRows (n m r : ℕ) (_z : Region) (v : Book n m r) : List ℝ :=
  v.traceScalars ++ package v.traceTests

theorem sizes_trace (n m r : ℕ) (z : Region) (v : Book n m r) :
    (traceRows n m r z v).length = 2100 := by
  rw [traceRows,List.length_append,package_size]
  change 3 + Certificate.extent
    [14,7,18,8,14,14,7,18,8,14,14,18,14,14,7,18,8,14,14,18,14] = 2100
  decide +kernel

#print axioms Admissible.traceScalars
#print axioms Admissible.traceTests
#print axioms sizes_trace
end Erdos1020.Slice.Traces.Moments
