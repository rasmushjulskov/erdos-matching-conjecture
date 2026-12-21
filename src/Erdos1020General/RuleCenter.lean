import Erdos1020General.RuleCubics

/-! Center the exterior moments and certify the three scalar inequalities and the matrix. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def third := v.tail 3-3*v.meanTail*v.tail 2+2*v.meanTail^2*v.tail 1
def fourth := v.tail 4-4*v.meanTail*v.tail 3+6*v.meanTail^2*v.tail 2-3*v.meanTail^3*v.tail 1

def centerList (z : Region) :=
  let J := baseCap n m r z
  let d := v.meanTail
  [v.third+J*v.va,(v.cut-d)*v.va-v.third,
   (v.cut-J-2*d)*v.third+(v.cut-d)*(J+d)*v.va-v.fourth]

def centerSheet : Sheet := ⟨2,![![v.va,v.third],![v.third,v.fourth]]⟩

def spreadPanel (z : Region) : Panel := ⟨v.cubicList z ++ v.centerList z,[v.centerSheet]⟩

end Book

theorem Admissible.third (h : Admissible u z) :
    u.book.third = powMass (kap n r) u.T (moved u.c (avg u.T u.c)) 3 := by
  simp only [Book.third,h.read_tail,h.meanTail]
  exact (centered_three _ _ _).symm

theorem Admissible.fourth (h : Admissible u z) :
    u.book.fourth = powMass (kap n r) u.T (moved u.c (avg u.T u.c)) 4 := by
  simp only [Book.fourth,h.read_tail,h.meanTail]
  exact (centered_four _ _ _).symm

theorem Admissible.centerSheet (h : Admissible u z) : u.book.centerSheet.holds := by
  have t := pow_gram h.frame.kap_pos.le u.T (moved u.c (avg u.T u.c)) ![1,2]
  rw [Book.centerSheet,h.third,h.fourth,h.va,spread]
  refine Eq.mp (congrArg Positive ?_) t
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Admissible.centerList (h : Admissible u z) : ∀ x ∈ u.book.centerList z, 0 ≤ x := by
  have a := centered_ends h.frame.kap_pos.le (fun i (_ : i ∈ u.T) => (h.caps i).1)
    h.separates.2.2 (avg u.T u.c)
  have f := h.va
  unfold spread at f
  simp only [← h.third,← h.fourth,← f] at a
  rw [← h.meanTail] at a
  obtain ⟨b,c,d⟩ := a
  have s : u.book.meanTail ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr h.frame.ratio_bounds.1.le) h.ordering.1
  simp only [Book.centerList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  refine ⟨?_,sub_nonneg.mpr c,sub_nonneg.mpr ?_,fun _ => trivial⟩
  · linarith only [b,mul_nonpos_of_nonpos_of_nonneg s h.split.2.1]
  linarith only [d]

theorem Admissible.spreadPanel (h : Admissible u z) : (u.book.spreadPanel z).holds := by
  simp only [Panel.holds,Book.spreadPanel,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies]
  exact ⟨⟨h.cubicList,h.centerList⟩,h.centerSheet,fun _ => trivial⟩

theorem spreadFits (v : Book n m r) (z : Region) : (v.spreadPanel z).fits 21 [2] := ⟨rfl,rfl⟩

def spreadRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.spreadPanel z).rows []

#print axioms Admissible.centerSheet
#print axioms Admissible.spreadPanel
#print axioms spreadFits
end Erdos1020.Slice.Traces.Moments
