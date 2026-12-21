import Erdos1020General.RuleMarks

/-! Power and endpoint matrices in each population and a joint matrix with a mark indicator. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

def upperSheet (P : ℕ → ℝ) (b : ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => b*P (f i+f j) - P (f i+f j+1)⟩

def lowerSheet (P : ℕ → ℝ) (a : ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => P (f i+f j+1) - a*P (f i+f j)⟩

def Book.indicator (v : Book n m r) : Sheet :=
  let f : Fin 3 → ℕ := ![1,2,1]
  let test : Fin 3 → Bool := ![false,false,true]
  ⟨3,fun i j => (if test i || test j then v.mark else v.S) (f i+f j)⟩

theorem Admissible.indicator (h : Admissible u z) : u.book.indicator.holds := by
  have t := condition_gram h.frame.kap_pos.le u.M u.c ![1,2,1] ![false,false,true]
  refine Eq.mp (congrArg Positive ?_) t
  ext i j
  change _ = (if (![false,false,true] : Fin 3 → Bool) i || ![false,false,true] j then
    u.book.mark else u.book.S) (![1,2,1] i + ![1,2,1] j)
  split <;> rfl

theorem Admissible.markForms (h : Admissible u z) (f : Fin d → ℕ) :
    (labelSheet u.book.mark f).holds ∧
    (intervalSheet u.book.mark (bottomMark n m r z) (topCap n m r z) f).holds ∧
    (intervalSheet u.book.mark (bottomMark n m r z) u.book.ceilingSharp f).holds ∧
    (upperSheet u.book.mark (topCap n m r z) f).holds ∧
    (lowerSheet u.book.mark (bottomMark n m r z) f).holds := by
  have p := h.frame.kap_pos.le
  have a : ∀ i ∈ u.M, bottomMark n m r z ≤ u.c i := fun i hi => (h.mark_bounds i hi).1
  have b : ∀ i ∈ u.M, u.c i ≤ topCap n m r z := fun i _ => (h.caps i).2
  exact ⟨pow_gram p u.M u.c f,pow_interval p a b f,
    pow_interval p a (fun i hi => (h.mark_bounds i hi).2) f,pow_endpoints p a b f⟩

theorem Admissible.tailForms (h : Admissible u z) (f : Fin d → ℕ) :
    (labelSheet u.book.tail f).holds ∧
    (intervalSheet u.book.tail (-baseCap n m r z) (topCap n m r z) f).holds ∧
    (upperSheet u.book.tail (topCap n m r z) f).holds ∧
    (lowerSheet u.book.tail (-baseCap n m r z) f).holds := by
  have p := h.frame.kap_pos.le
  have a : ∀ i ∈ u.T, -baseCap n m r z ≤ u.c i := fun i _ => (h.caps i).1
  have b : ∀ i ∈ u.T, u.c i ≤ topCap n m r z := fun i _ => (h.caps i).2
  rw [show u.book.tail = powMass (kap n r) u.T u.c from funext h.read_tail]
  exact ⟨pow_gram p u.T u.c f,pow_interval p a b f,pow_endpoints p a b f⟩

def Book.markTests (v : Book n m r) (z : Region) : List Sheet :=
  let top := topCap n m r z
  let lower := bottomMark n m r z
  let base := -baseCap n m r z
  [labelSheet v.mark ![0,1,2,3],intervalSheet v.mark lower top ![0,1,2],
   upperSheet v.mark top ![0,1,2],lowerSheet v.mark lower ![0,1,2],
   labelSheet v.tail ![1,2,3],intervalSheet v.tail base top ![1,2],
   upperSheet v.tail top ![1,2],lowerSheet v.tail base ![1,2],
   (labelSheet v.tail ![0,1,2,3]).times (1/(r:ℝ)),
   (intervalSheet v.tail base top ![0,1,2]).times (1/(r:ℝ)),
   intervalSheet v.mark lower v.ceilingSharp ![0,1,2],v.indicator]

theorem Admissible.markTests (h : Admissible u z) : ∀ a ∈ u.book.markTests z, a.holds := by
  have e : 0 ≤ 1/(r:ℝ) := by positivity
  obtain ⟨_,a,b,c,d⟩ := h.markForms ![0,1,2]
  obtain ⟨_,s,t,v⟩ := h.tailForms ![1,2]
  simp only [Book.markTests,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨(h.markForms ![0,1,2,3]).1,a,c,d,(h.tailForms ![1,2,3]).1,s,t,v,
    (h.tailForms ![0,1,2,3]).1.times e,(h.tailForms ![0,1,2]).2.1.times e,b,h.indicator,
    fun _ => trivial⟩

#print axioms Admissible.indicator
#print axioms Admissible.markForms
#print axioms Admissible.tailForms
#print axioms Admissible.markTests
end Erdos1020.Slice.Traces.Moments
