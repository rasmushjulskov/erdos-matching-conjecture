import Erdos1020General.RuleMarkedProducts

/-! All 218 extra signs and 71 extra matrices in the three regions close to a star. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def weightedOuter {d : ℕ} (a : Fin d → ℝ) (xs : List ℝ) := xs.map ((outerSheet a).times ·)

theorem weightedOuter_pos {d : ℕ} (a : Fin d → ℝ) {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ x) :
    ∀ A ∈ weightedOuter a xs, A.holds := by
  intro A hA
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hA
  exact (outerSheet_pos a).times (h x hx)

namespace Book
variable (v : Book n m r)

def top17 :=
  ![1,v.energy,v.q,v.mark 2,v.q^2,v.q*v.energy,v.e,v.q*v.e,v.e*v.energy,v.S 3,
    v.mark 3,v.S 4,v.mark 4,v.e^2,v.energy^2,v.z0,v.z1]

def both14 := ![1,v.e,v.energy,v.q,v.mark 2,v.q^2,v.va,v.cut,v.z0,v.z1,v.pi,v.sep,v.mark 3,v.S 3]

def markedOuter (z : Region) : Panel :=
  ⟨v.varianceList z,[outerSheet v.top17,outerSheet v.both14] ++
    weightedOuter ![1,v.q,v.energy,v.cut,v.z0,v.z1,v.e] (v.weights7 z) ++
    weightedOuter ![1,v.e,v.energy,v.q,v.z0,v.z1] (v.weights6 z)⟩

def tracePanel : Panel := ⟨v.traceScalars,v.traceTests⟩

def markedPanel (z : Region) : Panel :=
  ((((((((v.markPanel z).add (v.costs z)).add (v.refusals z)).add (v.linkPanel z)).add
    (v.orderPanel z)).add (v.spreadPanel z)).add v.anchorPanel).add v.tracePanel).add
      (v.markedOuter z)

end Book

theorem Admissible.markedOuter (h : Admissible u z) (hz : marked z = true) :
    (u.book.markedOuter z).holds := by
  refine ⟨h.varianceList hz,?_⟩
  simp only [Book.markedOuter,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨⟨⟨outerSheet_pos _,outerSheet_pos _,fun _ => trivial⟩,weightedOuter_pos _ (h.weights7 hz)⟩,
    weightedOuter_pos _ h.weights6⟩

theorem Admissible.tracePanel (h : Admissible u z) : u.book.tracePanel.holds :=
  ⟨h.traceScalars,h.traceTests⟩

theorem Admissible.markedPanel (h : Admissible u z) (hz : marked z = true) :
    (u.book.markedPanel z).holds :=
  (((((((h.markPanel.add (h.costs hz)).add h.refusals).add h.linkPanel).add
    h.orderPanel).add h.spreadPanel).add h.anchorPanel).add h.tracePanel).add (h.markedOuter hz)

theorem outerFits (v : Book n m r) (z : Region) :
    (v.markedOuter z).fits 8 [17,14,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,6,6,6,6] :=
  ⟨rfl,rfl⟩

theorem traceFits (v : Book n m r) :
    v.tracePanel.fits 3 [14,7,18,8,14,14,7,18,8,14,14,18,14,14,7,18,8,14,14,18,14] :=
  ⟨rfl,rfl⟩

theorem markedFits (v : Book n m r) (z : Region) : (v.markedPanel z).fits 218 more :=
  ((((((((markFits v z).add (costFits v z)).add (refusalFits v z)).add (linkFits v z)).add
    (orderFits v z)).add (spreadFits v z)).add (anchorFits v)).add (traceFits v)).add (outerFits v z)

def outerRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.markedOuter z).rows []
def markedRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.markedPanel z).rows []

theorem markedCount (n m r : ℕ) (z : Region) (v : Book n m r) :
    (markedRows n m r z v).length = 3357 := by
  rw [markedRows,Panel.length (markedFits _ _)]
  decide +kernel

#print axioms Admissible.markedPanel
#print axioms markedFits
#print axioms markedCount
end Erdos1020.Slice.Traces.Moments
