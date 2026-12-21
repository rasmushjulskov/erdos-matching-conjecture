import Erdos1020General.ReduceDelete

/-! Recover redundant joint entries from the affine directions and the two fields. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def jointCov (i j : Fin 12) :=
  v.jointProduct i j - v.raw (coded i) (code i).2 * v.raw (coded j) (code j).2

def reducedFirst (i j : Fin 12) :=
  if j.val < 3 then v.jointCov i j
  else if j = 3 then lowWeight (m+1) r * v.jointCov i 0
  else if i = 4 ∧ j = 4 then v.get .h1
  else v.get (.first i j)

def reducedMove (i j : Fin 12) :=
  if j.val < 3 then v.jointCov i j
  else if j = 3 then
    lowWeight (m+1) r * (v.field (coded i) .U (code i).2 - v.offset * v.raw (coded i) (code i).2)
  else if j = 4 then v.field (coded i) .J (code i).2
  else v.get (.move i j)

def jointKey : Key → ℝ
  | .first i j => v.reducedFirst i j
  | .move i j => v.reducedMove i j
  | k => v.get k

def projected := v.withKeys v.jointKey

end Book

theorem affine_direction (u : Setup n m r) (j : Fin 12) (l : j.val < 3) :
    ∃ c : Fin n → ℝ, jointFlags m r u.G u.H j = plain (lin c) ∧
      jointRows m r u.G u.H j = lin c := by
  have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases e with rfl|rfl|rfl
  · exact ⟨u.c,rfl,rfl⟩
  · exact ⟨fun i => u.c i^2,rfl,rfl⟩
  exact ⟨fun i => u.c i^3,rfl,rfl⟩

theorem Admissible.jointCov (h : Admissible u z) (i j : Fin 12) (l : j.val < 3) :
    u.book.jointCov i j = cov r (jointRows m r u.G u.H i) (jointRows m r u.G u.H j) := by
  obtain ⟨c,a,b⟩ := affine_direction u j l
  have e : Same r (Traces.project r u.H (jointFlags m r u.G u.H i)) (jointRows m r u.G u.H i) :=
    Direction.agree _ _ _ _ _
  rw [Book.jointCov,h.jointProduct,code_mean,code_mean,cov,a,b,product_comm,product_plain]
  congr 1
  rw [ip,comm,← ip]
  exact e.ip (fun _ _ => rfl)

theorem Admissible.reducedFirst (h : Admissible u z) (i j : Fin 12) :
    u.book.reducedFirst i j = u.book.get (.first i j) := by
  change _ = linearGram r (jointRows m r u.G u.H i) (jointRows m r u.G u.H j)
  have hr := h.frame.hr
  rw [Book.reducedFirst]
  split
  · rename_i l
    obtain ⟨c,_,b⟩ := affine_direction u j l
    rw [h.jointCov i j l,b,gram_lin (by omega) h.frame.within]
  split
  · subst j
    rw [gram_flip,h.jointCov i 0 (by decide)]
    exact (h.frame.row_first u.G u.H i).symm
  split
  · rename_i e
    rw [e.1,e.2,row_hit,read_h1]
  rfl

theorem Admissible.reducedMove (h : Admissible u z) (i j : Fin 12) :
    u.book.reducedMove i j = u.book.get (.move i j) := by
  change _ = ip r (D r (jointRows m r u.G u.H i)) (jointRows m r u.G u.H j)
  have hr := h.frame.hr
  have t := h.frame.row_move u.G u.H i
  rw [Book.reducedMove]
  split
  · rename_i l
    obtain ⟨c,_,b⟩ := affine_direction u j l
    rw [h.jointCov i j l,b,disjoint_lin (by omega) h.frame.room_all]
  split
  · subst j
    rw [code_field,code_mean,h.read_offset,D_symmetric (by omega) h.frame.within]
    exact t.1.symm
  split
  · subst j
    rw [code_field,D_symmetric (by omega) h.frame.within]
    exact t.2.symm
  rfl

theorem Admissible.projected (h : Admissible u z) : u.book.projected = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  cases k <;> try rfl
  · exact h.reducedFirst _ _
  exact h.reducedMove _ _

#print axioms Admissible.jointCov
#print axioms Admissible.reducedFirst
#print axioms Admissible.reducedMove
#print axioms Admissible.projected
end Erdos1020.Slice.Traces.Moments
