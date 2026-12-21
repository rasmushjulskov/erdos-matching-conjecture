import Erdos1020General.ReduceStates

/-! Unconditional raw moments from uniform sampling, one insertion or the linear projection. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def plainRaw (s : ℕ) (p : List ℕ) := draw s n v.allPower p
def gainRaw (j : ℕ) :=
  (v.mu * inflation n r * v.S j + lowWeight (m+1) r * v.S (j+1) -
    lowWeight m r * v.raw .w [j])/upWeight m r

def restoreKey : Key → ℝ
  | .moment .p (.raw p) => v.plainRaw r p
  | .moment .o (.raw p) => v.plainRaw (r-1) p
  | .moment .w (.raw p) => v.crossRow [] p
  | k => v.get k

def restore := v.withKeys v.restoreKey

def gainKey : Key → ℝ
  | .moment .g (.raw [j]) => v.gainRaw j
  | .moment .g (.field .J []) =>
      (lowWeight (m+1) r*(v.field .w .U []-v.offset*v.h) -
        lowWeight m r*v.field .w .J []) / upWeight m r
  | k => v.get k

def project := v.withKeys v.gainKey

end Book

theorem Admissible.plainRaw (h : Admissible u z) {s : ℕ} (hs : s ≤ n) (p : List ℕ) :
    u.book.plainRaw s p = mean s (monomial u.c p) := by
  rw [Book.plainRaw,funext h.read_all,mean,space,
    sample (by simpa using hs : s ≤ (univ : Row n).card),card_univ,Fintype.card_fin]

theorem Admissible.restoreKey (h : Admissible u z) (k : Key) :
    u.book.restoreKey k = u.book.get k := by
  unfold Book.restoreKey
  split
  · rename_i p
    change _ = u.book.raw .p p
    rw [row_mean,h.plainRaw h.frame.within.le]
    rfl
  · rename_i p
    change _ = u.book.raw .o p
    rw [read_raw,h.plainRaw (le_trans (Nat.sub_le _ _) h.frame.within.le),
      ← JointAvg.lower h.frame.within.le]
    simp only [Tag.value,one_mul]
    rfl
  · rename_i p
    change _ = u.book.raw .w p
    rw [h.crossRow,read_raw]
    simp only [show monomial u.c [] = fun _ => 1 by rfl,mul_one]
    rfl
  rfl

theorem Admissible.gainRaw (h : Admissible u z) (j : ℕ) :
    u.book.gainRaw j = u.book.raw .g [j] := by
  rw [Book.gainRaw,h.read_mu,read_S,read_S,row_mean,row_mean]
  rw [show u.row .w [j] = fun X => nested (r-1) u.H X * power u.c j X by
    ext X; rw [Setup.row,mono_single],
    show u.row .g [j] = fun X => ind u.G X * power u.c j X by
    ext X; rw [Setup.row,mono_single]]
  exact (h.frame.raw_gain u.G u.H j).symm

theorem Admissible.project (h : Admissible u z) : u.book.project = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.gainKey
  split
  · exact h.gainRaw _
  · change _ = u.book.field .g .J []
    simp only [row_field,h.read_offset,h.read_h,(row_one u).2.2.1,(row_one u).2.1]
    exact (h.frame.field_gain u.G u.H).symm
  rfl

theorem Admissible.restore (h : Admissible u z) : u.book.restore = u.book :=
  Book.withKeys_eq _ h.restoreKey

#print axioms Admissible.plainRaw
#print axioms Admissible.gainRaw
#print axioms Admissible.project
#print axioms Admissible.restore
end Erdos1020.Slice.Traces.Moments
