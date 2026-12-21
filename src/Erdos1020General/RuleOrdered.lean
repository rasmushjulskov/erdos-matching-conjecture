import Erdos1020General.RuleLinks

/-! Ordered exterior links on both layers, and ordered costs on the marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def linkSize (r : ℕ) (l one : Bool) : ℝ :=
  if one then ((level r l - 1:ℕ):ℝ) else level r l

def Book.linkCov (v : Book n m r) (l one : Bool) (j : ℕ) :=
  linkSize r l one * (v.linked l one j / outSize m r -
    (v.volume j / outSize m r)*(v.linked l one 0 / outSize m r))

theorem Admissible.linkCov (h : Admissible u z) (l one : Bool) (j : ℕ) :
    u.book.linkCov l one j =
      linkSize r l one * pairCov u.T (fun i => u.c i^j) (u.linkedFn l one) := by
  simp only [Book.linkCov,h.out_size,h.link_sum,h.volume,sitePower,pow_zero,one_mul,pairCov,avg]

theorem Admissible.link_order (h : Admissible u z) (l one : Bool) :
    OrderedMoments u.T u.c (u.linkedFn l one) (-baseCap n m r z) u.book.cut := by
  have a := (box_endpoints h.region).2.1
  cases l
  · have t := h.frame.cut_links h.line h.next a
    cases one
    · exact t.1
    exact t.2
  have t := h.frame.lower_cut_links h.line h.next a
  cases one
  · exact t.1
  exact t.2

def Book.orderedList (v : Book n m r) (z : Region) (l one : Bool) :=
  let a := v.linkCov l one 1
  let b := v.linkCov l one 2
  [a,(v.cut+v.meanTail)*a-b,b-(-baseCap n m r z+v.meanTail)*a]

theorem Admissible.orderedList (h : Admissible u z) (l one : Bool) :
    ∀ x ∈ u.book.orderedList z l one, 0 ≤ x := by
  obtain ⟨a,b,c⟩ := h.link_order l one
  have size : 0 ≤ linkSize r l one := by cases one <;> exact Nat.cast_nonneg _
  simp only [Book.orderedList,h.linkCov,h.meanTail,pow_one,List.forall_mem_cons,
    List.not_mem_nil,false_implies]
  refine ⟨mul_nonneg size a,sub_nonneg.mpr ?_,sub_nonneg.mpr ?_,fun _ => trivial⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left c size
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left b size

def Book.layerOrder (v : Book n m r) (z : Region) (l : Bool) :=
  v.orderedList z l false ++ v.orderedList z l true ++ [v.q*v.missed l 0-v.missed l 1]

theorem Admissible.layerOrder (h : Admissible u z) (l : Bool) :
    ∀ x ∈ u.book.layerOrder z l, 0 ≤ x := by
  simp only [Book.layerOrder,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies]
  exact ⟨⟨h.orderedList l false,h.orderedList l true⟩,h.mark_order l,fun _ => trivial⟩

def Book.orderPanel (v : Book n m r) (z : Region) : Panel :=
  ⟨v.layerOrder z false ++ v.layerOrder z true,[]⟩

theorem Admissible.orderPanel (h : Admissible u z) : (u.book.orderPanel z).holds :=
  ⟨List.forall_mem_append.mpr ⟨h.layerOrder false,h.layerOrder true⟩,fun _ ha => by cases ha⟩

theorem orderFits (v : Book n m r) (z : Region) : (v.orderPanel z).fits 14 [] := ⟨rfl,rfl⟩

def orderRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.orderPanel z).rows []

#print axioms Admissible.orderPanel
#print axioms orderFits
end Erdos1020.Slice.Traces.Moments
