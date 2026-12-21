import Erdos1020General.RuleLoss

/-! All 147 scalar bounds from exterior loss, including their interval products. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def costHead (z : Region) :=
  [v.z0,1-v.z0,v.z1,1-v.z1,v.t0,1-v.t0,v.t1,1-v.t1,v.p0,1-v.p0,v.p1,1-v.p1,
   v.p0-v.t0,v.t0-xParam m*v.p0,v.p1-v.t1,v.t1-xParam m*v.p1,v.p1-v.p0,
   v.pi-piMin m,(v.pi-baseRate z)*(highRate z-v.pi),(v.q-v.sep)*(topCap n m r z-v.q),v.largest]

def lossList (z : Region) :=
  [v.cost0-feeTop m r*v.t0,v.cost1-feeLow m r*v.t1,v.lossResidual,
   v.z0-v.z1,v.t1-v.t0,v.pi-baseRate z,highRate z-v.pi,v.z0-baseRate z,
   highRate z/upWeight m (r-1)-v.z0,1-v.z0-v.p0,1-v.z1-v.p1,topCap n m r z-v.q,
   v.lastResidual,v.gain-awayMin m r]

def scalarList (z : Region) :=
  [1,v.e-eLo (m+1) r z,eHi (m+1) r z-v.e,v.energy-vLo (m+1) r z,vHi (m+1) r z-v.energy,
   topCap n m r z-v.q,v.q,v.pi-baseRate z,highRate z-v.pi]

def costs (z : Region) : Panel :=
  ⟨v.costHead z ++ (v.lossList z).flatMap (fun x => (v.scalarList z).map (x*·)),[]⟩

end Book

theorem Admissible.q_le (h : Admissible u z) : u.book.q ≤ topCap n m r z :=
  h.ordering.2.2.2.2.2.trans h.upperCap

theorem Admissible.costHead (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.costHead z, 0 ≤ x := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,i⟩,⟨j,k⟩,l,t⟩ := h.rates
  obtain ⟨⟨o,p⟩,q,w⟩ := h.last_rates
  obtain ⟨al,be⟩ := h.interval hz
  simp only [Book.costHead,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨a,sub_nonneg.mpr b,c,sub_nonneg.mpr d,e,sub_nonneg.mpr f,g,sub_nonneg.mpr i,
    j,sub_nonneg.mpr k,l,sub_nonneg.mpr t,sub_nonneg.mpr p,sub_nonneg.mpr o,
    sub_nonneg.mpr w,sub_nonneg.mpr q,sub_nonneg.mpr h.coupled.2.2.1,sub_nonneg.mpr h.floors.1,
    mul_nonneg (sub_nonneg.mpr al) (sub_nonneg.mpr be),
    mul_nonneg (sub_nonneg.mpr h.ordering.2.2.2.2.1) (sub_nonneg.mpr h.q_le),
    h.largest,fun _ => trivial⟩

theorem Admissible.lossList (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.lossList z, 0 ≤ x := by
  obtain ⟨a,b,_,c,d⟩ := h.coupled
  obtain ⟨l,t⟩ := h.interval hz
  obtain ⟨e,f⟩ := h.z0_range hz
  simp only [Book.lossList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨sub_nonneg.mpr h.budget.1,sub_nonneg.mpr h.budget.2,h.lossResidual,
    sub_nonneg.mpr a,sub_nonneg.mpr b,sub_nonneg.mpr l,sub_nonneg.mpr t,sub_nonneg.mpr e,
    sub_nonneg.mpr f,sub_nonneg.mpr c,sub_nonneg.mpr d,sub_nonneg.mpr h.q_le,
    h.lastResidual,sub_nonneg.mpr h.floors.2,fun _ => trivial⟩

theorem Admissible.scalarList (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.scalarList z, 0 ≤ x := by
  obtain ⟨a,b,c,d⟩ := h.bounds
  obtain ⟨l,t⟩ := h.interval hz
  simp only [Book.scalarList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨zero_le_one,sub_nonneg.mpr a,sub_nonneg.mpr b,sub_nonneg.mpr c,sub_nonneg.mpr d,
    sub_nonneg.mpr h.q_le,h.ordering.1,sub_nonneg.mpr l,sub_nonneg.mpr t,fun _ => trivial⟩

theorem Admissible.costs (h : Admissible u z) (hz : marked z = true) :
    (u.book.costs z).holds := by
  refine ⟨?_,fun a ha => by cases ha⟩
  rw [Book.costs,List.forall_mem_append]
  refine ⟨h.costHead hz,?_⟩
  intro x hx
  obtain ⟨y,hy,hyx⟩ := List.mem_flatMap.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hyx
  exact mul_nonneg (h.lossList hz y hy) (h.scalarList hz w hw)

theorem costFits (v : Book n m r) (z : Region) : (v.costs z).fits 147 [] := ⟨rfl,rfl⟩

def costRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.costs z).rows []

#print axioms Admissible.costs
#print axioms costFits
end Erdos1020.Slice.Traces.Moments
