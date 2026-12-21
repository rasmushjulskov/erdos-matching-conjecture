import Erdos1020General.RuleOrdered

/-! Cubic bounds with either endpoint of the cut and two choices of upper cap. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def cubic (w C : ℝ) :=
  let d := -Traces.ratio m r*C
  2*d*v.energy+(C-d)^2*markScale n m r*v.q+
    w*(v.energy-markScale n m r*(1+Traces.ratio m r)*C^2) - v.S 3

def cubic0 (w C : ℝ) :=
  C^2*markScale n m r*v.q+w*(v.energy-markScale n m r*C^2) - v.S 3

def cutList (z : Region) (w : ℝ) :=
  let C := topCap n m r z
  let a := v.energy-vLo (m+1) r z
  let b := vHi (m+1) r z-v.energy
  [v.cubic w C,v.cubic0 w C,v.cubic w v.ceilingSharp,(w-v.meanTail)*(v.q-w),
    a*(w-bottomMark n m r z),a*(C-w),b*(w-bottomMark n m r z),b*(C-w)]

def cubicList (z : Region) :=
  v.cutList z v.sep ++ v.cutList z v.cut ++
    [v.cut*v.tail 2-v.tail 3,v.linkCap false*v.tail 2-v.tail 3]

end Book

theorem Admissible.cubics (h : Admissible u z) {w C : ℝ} (s : Separates u.M u.T u.c w)
    (hi : ∀ i ∈ u.M, u.c i ≤ C) :
    0 ≤ u.book.cubic w C ∧ 0 ≤ u.book.cubic0 w C := by
  simp only [Book.cubic,Book.cubic0,read_energy,read_S,h.read_q,sub_nonneg]
  exact ⟨h.frame.cubic (zero_sum u) s hi,h.frame.cubic_zero (zero_sum u) s hi⟩

theorem Admissible.cutList (h : Admissible u z) {w : ℝ} (s : Separates u.M u.T u.c w)
    (l : u.book.meanTail ≤ w) (t : w ≤ u.book.q) :
    ∀ x ∈ u.book.cutList z w, 0 ≤ x := by
  obtain ⟨a,b⟩ := h.cubics s fun i _ => (h.caps i).2
  have c := (h.cubics s fun i _ => (h.pointBounds i).2.1).1
  have d := sub_nonneg.mpr (h.ordering.2.1.trans l)
  have e := sub_nonneg.mpr (t.trans h.q_le)
  have f := sub_nonneg.mpr h.bounds.2.2.1
  have g := sub_nonneg.mpr h.bounds.2.2.2
  simp only [Book.cutList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨a,b,c,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t),
    mul_nonneg f d,mul_nonneg f e,mul_nonneg g d,mul_nonneg g e,fun _ => trivial⟩

theorem Admissible.cubicList (h : Admissible u z) : ∀ x ∈ u.book.cubicList z, 0 ≤ x := by
  obtain ⟨_,_,a,b,c,_⟩ := h.ordering
  have p := h.frame.kap_pos.le
  simp only [Book.cubicList,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies]
  refine ⟨⟨h.cutList h.separates.1 (a.trans b) c,h.cutList h.separates.2 a (b.trans c)⟩,
    sub_nonneg.mpr ?_,sub_nonneg.mpr ?_,fun _ => trivial⟩
  · rw [h.read_tail,h.read_tail]
    exact end_cubic p h.separates.2.2
  rw [h.read_tail,h.read_tail]
  exact end_cubic p (h.linkCap false)

#print axioms Admissible.cubics
#print axioms Admissible.cubicList
end Erdos1020.Slice.Traces.Moments
