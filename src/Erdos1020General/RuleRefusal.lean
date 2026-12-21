import Erdos1020General.RuleCosts

/-! The selector refusal mean, secant costs and variance constraint. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def refusal := v.get .rmean

def secant (d : ℕ) :=
  Score m (r-1)
    (lineCost m 0 (failure m (r-1) ^ d) v.t0 v.p0)
    (lineCost m 0 (lowerFail m (r-1) ^ d) v.t1 v.p1)

def refusals (z : Region) : Panel :=
  let c := lowWeight m (r-1)-slope m*v.refusal
  ⟨[v.refusal,v.secant 1-v.refusal,c],
    [⟨3,refusalMatrix (v.secant 2) v.refusal c (markCost m (baseRate z))⟩]⟩

end Book

theorem Admissible.secant (h : Admissible u z) (d : ℕ) :
    u.book.secant d = refusalCap m (r-1) d u.M u.T u.last u.G u.H := by
  have hr := h.frame.hr
  unfold refusalCap
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rfl

theorem Admissible.refusals (h : Admissible u z) : (u.book.refusals z).holds := by
  obtain ⟨a,b,c,d⟩ := h.selector
  simp only [Panel.holds,Book.refusals,h.secant,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨⟨a,sub_nonneg.mpr b,sub_nonneg.mpr c,fun _ => trivial⟩,d,fun _ => trivial⟩

theorem refusalFits (v : Book n m r) (z : Region) : (v.refusals z).fits 3 [3] := ⟨rfl,rfl⟩

def selectorRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.refusals z).rows []

#print axioms Admissible.refusals
#print axioms refusalFits
end Erdos1020.Slice.Traces.Moments
