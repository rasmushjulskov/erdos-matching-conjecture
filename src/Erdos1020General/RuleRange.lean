import Erdos1020General.RulePowers

/-! The scalar products and the six matrices from the two parameter intervals. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def vLo (k r : ℕ) (z : Region) : ℝ :=
  let v := (coordinates k r (∅ : Family (k*r-1)) (fun _ => 0)).vStar
  match z with
  | .low => floorV k r
  | .high => 11/10*v
  | .small | .medium | .large => 17/20*v
  | _ => 1/1000

theorem Admissible.bounds (h : Admissible u z) :
    eLo (m+1) r z ≤ u.book.e ∧ u.book.e ≤ eHi (m+1) r z ∧
    vLo (m+1) r z ≤ u.book.energy ∧ u.book.energy ≤ vHi (m+1) r z := by
  obtain ⟨a,b,c⟩ := box_endpoints h.region
  refine ⟨a,b,?_,c⟩
  have t := h.region
  cases z <;> simp only [InRegion,Near] at t
  · exact t.2.2.1
  · exact t.2.2.1
  · exact t.2.2.1
  · exact t.2.2.1
  · exact t.1.2.2.1
  · exact t.1.2.2.1
  · exact t.1.2.2.1

def outerSheet {d : ℕ} (a : Fin d → ℝ) : Sheet := ⟨d,fun i j => a i * a j⟩

theorem outerSheet_pos {d : ℕ} (a : Fin d → ℝ) : (outerSheet a).holds := Positive.outer a

def brackets {d : ℕ} (f : Fin d → ℝ) (a x b : ℝ) :=
  [(outerSheet f).times (x-a),(outerSheet f).times (b-x),(outerSheet f).times ((b-x)*(x-a))]

theorem brackets_pos {d : ℕ} (f : Fin d → ℝ) {a b x : ℝ} (l : a ≤ x) (t : x ≤ b) :
    ∀ A ∈ brackets f a x b, A.holds := by
  have p := outerSheet_pos f
  simp only [brackets,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨p.times (sub_nonneg.mpr l),p.times (sub_nonneg.mpr t),
    p.times (mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr l)),fun _ => trivial⟩

def Book.scalars (v : Book n m r) : Fin 12 → ℝ :=
  ![1,v.e,v.energy,v.S 3,v.S 4,v.e^2,v.e*v.energy,v.energy^2,
    v.raw .h [1],v.raw .h [1,1],v.raw .h [2],v.raw .t [1,1]]

def Book.boxTests (v : Book n m r) (z : Region) :=
  let f := ![1,v.e,v.energy]
  [outerSheet v.scalars] ++ brackets f (eLo (m+1) r z) v.e (eHi (m+1) r z) ++
    brackets f (vLo (m+1) r z) v.energy (vHi (m+1) r z)

theorem Admissible.boxTests (h : Admissible u z) : ∀ a ∈ u.book.boxTests z, a.holds := by
  obtain ⟨a,b,c,d⟩ := h.bounds
  simp only [Book.boxTests,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨⟨outerSheet_pos _,brackets_pos _ a b⟩,brackets_pos _ c d⟩

def rangeRows (n m r : ℕ) (z : Region) (v : Book n m r) :=
  package (v.powerTests ++ v.boxTests z)

theorem sizes_range (n m r : ℕ) (z : Region) (v : Book n m r) :
    (rangeRows n m r z v).length = 149 := by
  rw [rangeRows,package_size]
  change Certificate.extent [4,3,4,3,2,12,3,3,3,3,3,3] = 149
  decide +kernel

#print axioms Admissible.bounds
#print axioms brackets_pos
#print axioms Admissible.boxTests
#print axioms sizes_range
end Erdos1020.Slice.Traces.Moments
