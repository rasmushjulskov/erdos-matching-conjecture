import Erdos1020General.RuleRestore

/-! Three joint matrices in the indicated subsets of the twelve features. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

abbrev Array2 (d : ℕ) := Fin d → Fin d → ℝ

def spectrum (n r : ℕ) (C W : Array2 d) : List Sheet :=
  [⟨d,fun i j => W i j + lo r (n-r)*C i j⟩,
   ⟨d,fun i j => hi r (n-r)*C i j - W i j⟩]

theorem spectrum_pos {C W : Array2 d}
    (h : Positive (fun i j => W i j + lo r (n-r)*C i j) ∧
      Positive (fun i j => hi r (n-r)*C i j - W i j)) :
    ∀ a ∈ spectrum n r C W, a.holds := by
  simp only [spectrum,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨h.1,h.2,fun _ => trivial⟩

def Book.jointR (v : Book n m r) (i j : Fin 9) :=
  let p := keepBand i
  let q := keepBand j
  v.jointProduct p q - v.raw (coded p) (code p).2 * v.raw (coded q) (code q).2 - v.first p q

def Book.jointW (v : Book n m r) (i j : Fin 9) :=
  v.move (keepBand i) (keepBand j) - v.first (keepBand i) (keepBand j)

def Book.jointTests (v : Book n m r) : List Sheet :=
  ⟨11,fun i j => v.first (keepLinear i) (keepLinear j)⟩ :: spectrum n r v.jointR v.jointW

theorem Admissible.jointR (h : Admissible u z) : u.book.jointR =
    jointResidual r u.H (fun i => jointFlags m r u.G u.H (keepBand i))
      (fun i => jointRows m r u.G u.H (keepBand i)) := by
  ext i j
  simp only [Book.jointR,h.jointProduct,code_mean,read_first,jointResidual]

theorem Admissible.jointW (h : Admissible u z) :
    u.book.jointW = W r (fun i => jointRows m r u.G u.H (keepBand i)) := by
  ext i j
  simp only [Book.jointW,h.read_move,read_first,W]

theorem Admissible.jointTests (h : Admissible u z) : ∀ a ∈ u.book.jointTests, a.holds := by
  rw [Book.jointTests,List.forall_mem_cons,h.jointR,h.jointW]
  refine ⟨?_,spectrum_pos (h.frame.joint_tests h.line.toPair)⟩
  simp only [Sheet.holds,read_first]
  exact joint_first m r u.G u.H

def jointRowsList (n m r : ℕ) (_z : Region) (v : Book n m r) : List ℝ := package v.jointTests

theorem sizes_joint (n m r : ℕ) (z : Region) (v : Book n m r) :
    (jointRowsList n m r z v).length = 156 := by
  rw [jointRowsList,package_size]
  change Certificate.extent [11,9,9] = 156
  decide +kernel

#print axioms Admissible.jointR
#print axioms Admissible.jointW
#print axioms Admissible.jointTests
#print axioms sizes_joint
end Erdos1020.Slice.Traces.Moments
