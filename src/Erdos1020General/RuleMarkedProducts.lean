import Erdos1020General.RuleTally

/-! Nonnegative multipliers for the last marked matrices and variance bounds. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def weights7 (z : Region) :=
  let C := topCap n m r z
  [v.q,C-v.q,v.q-v.meanTail,v.cut-v.meanTail,v.sep-v.cut,v.linkCap true-v.cut,
   v.va,v.quad C,v.mark 2/markScale n m r-v.q^2,v.pi-baseRate z,highRate z-v.pi,
   v.z0,v.z1,v.z0-v.z1,v.e-eLo (m+1) r z,eHi (m+1) r z-v.e,
   v.energy-vLo (m+1) r z,vHi (m+1) r z-v.energy]

def weights6 (z : Region) :=
  [(v.e-eLo (m+1) r z)*(eHi (m+1) r z-v.e),
   (v.energy-vLo (m+1) r z)*(vHi (m+1) r z-v.energy),1-v.z0,v.mark 2,v.vm,v.gain,1-v.gain]

def varianceList (z : Region) :=
  let C := topCap n m r z
  let V := vHi (m+1) r z
  [(V-v.va)*v.va,(V-v.va-markScale n m r*(1+Traces.ratio m r)*v.q^2)*v.va,
   ((C-v.q)*(v.q-v.sep))*v.va,(highRate z-v.pi)*v.va,(v.pi-baseRate z)*v.va,
   v.quad C*v.va,(C-v.q)*v.vm,v.q*v.vm]

end Book

theorem Admissible.nonneg_mark (h : Admissible u z) : 0 ≤ u.book.mark 2 := by
  rw [read_mark]
  exact mul_nonneg h.frame.kap_pos.le (sum_nonneg fun i _ => sq_nonneg _)

theorem Admissible.mark_ratio (h : Admissible u z) :
    0 ≤ u.book.mark 2 / markScale n m r - u.book.q^2 := by
  rw [sub_nonneg,le_div_iff₀ h.scale_pos,mul_comm]
  exact sub_nonneg.mp h.split.1

theorem Admissible.weights7 (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.weights7 z, 0 ≤ x := by
  obtain ⟨a,_,b,c,d,_⟩ := h.ordering
  obtain ⟨l,w⟩ := h.interval hz
  obtain ⟨e,f,g,k⟩ := h.bounds
  simp only [Book.weights7,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨a,sub_nonneg.mpr h.q_le,sub_nonneg.mpr ((b.trans c).trans d),
    sub_nonneg.mpr b,sub_nonneg.mpr c,sub_nonneg.mpr (h.linkCap true _ h.next.mem),
    h.split.2.1,h.quad h.upperCap,h.mark_ratio,sub_nonneg.mpr l,sub_nonneg.mpr w,
    h.rates.1.1,h.rates.2.1.1,sub_nonneg.mpr h.coupled.1,
    sub_nonneg.mpr e,sub_nonneg.mpr f,sub_nonneg.mpr g,sub_nonneg.mpr k,fun _ => trivial⟩

theorem Admissible.weights6 (h : Admissible u z) : ∀ x ∈ u.book.weights6 z, 0 ≤ x := by
  obtain ⟨e,f,g,k⟩ := h.bounds
  simp only [Book.weights6,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f),
    mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr k),sub_nonneg.mpr h.rates.1.2,
    h.nonneg_mark,h.split.1,h.gain_range.1,sub_nonneg.mpr h.gain_range.2,fun _ => trivial⟩

theorem Admissible.varianceList (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.varianceList z, 0 ≤ x := by
  obtain ⟨a,b,c⟩ := h.split
  have t := h.bounds.2.2.2
  obtain ⟨l,w⟩ := h.interval hz
  have p := mul_nonneg (mul_nonneg h.scale_pos.le
    (add_nonneg zero_le_one h.frame.ratio_bounds.1.le)) (sq_nonneg u.book.q)
  simp only [Book.varianceList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨mul_nonneg (by linarith only [c,p,a,t]) b,mul_nonneg (by linarith only [c,a,t]) b,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h.q_le) (sub_nonneg.mpr h.ordering.2.2.2.2.1)) b,
    mul_nonneg (sub_nonneg.mpr w) b,mul_nonneg (sub_nonneg.mpr l) b,
    mul_nonneg (h.quad h.upperCap) b,mul_nonneg (sub_nonneg.mpr h.q_le) a,
    mul_nonneg h.ordering.1 a,fun _ => trivial⟩

#print axioms Admissible.weights7
#print axioms Admissible.weights6
#print axioms Admissible.varianceList
end Erdos1020.Slice.Traces.Moments
