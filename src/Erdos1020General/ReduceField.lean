import Erdos1020General.ReduceAway

/-! Recover the plain upper field moments from raw flag moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def awayCov (a : Tag) (w : ℝ) (p : List ℕ) :=
  (v.away a p - v.away .p p * w)/rate n r

def plainField (p : List ℕ) : Charge → ℝ
  | .U => v.offset * v.raw .p p - v.awayCov .t v.mu p / lowWeight (m+1) r
  | .J => -v.awayCov .w v.h p

def upperKey : Key → ℝ
  | .moment .p (.field b p) => v.plainField p b
  | k => v.get k

def upperFields := v.withKeys v.upperKey

end Book

theorem raw_one_ip (u : Setup n m r) (p : List ℕ) :
    u.book.raw .p p = ip r (fun _ => 1) (monomial u.c p) := by
  rw [row_mean]
  simp only [ip,dot,one_mul]
  rfl

theorem Admissible.away_plain (h : Admissible u z) (p : List ℕ) :
    u.book.away .p p = mean r (offMoment r u.c p) := by
  rw [h.away .p _ (raw_one_ip u)]
  simp only [ip,dot,one_mul]
  rfl

theorem Admissible.awayCov (h : Admissible u z) (a : Tag) (f : Row n → ℝ)
    (ha : ∀ q, u.book.raw a q = ip r f (monomial u.c q)) (p : List ℕ) :
    u.book.awayCov a (mean r f) p = cov r f (shiftedOff r u.c p) := by
  unfold shiftedOff
  rw [Book.awayCov,h.away _ f ha,h.away_plain,centre h.frame.within.le,ip,ip,comm _ f]

theorem raw_t_ip (u : Setup n m r) (p : List ℕ) :
    u.book.raw .t p = ip r (upperTest m r u.G u.H) (monomial u.c p) := row_mean _ _ _

theorem raw_w_ip (u : Setup n m r) (p : List ℕ) :
    u.book.raw .w p = ip r (nested (r-1) u.H) (monomial u.c p) := row_mean _ _ _

theorem Admissible.plainField (h : Admissible u z) (p : List ℕ) (b : Charge) :
    u.book.plainField p b = u.book.field .p b p := by
  rw [row_field]
  cases b
  · rw [Book.plainField,h.read_mu,h.read_offset,h.awayCov .t _ (raw_t_ip u),row_mean]
    exact (field_U h.frame _ _ _ _).symm
  rw [Book.plainField,h.read_h,← lower_identity h.frame.within.le,
    h.awayCov .w _ (raw_w_ip u)]
  exact (field_J h.frame _ _ _).symm

theorem Admissible.upperFields (h : Admissible u z) : u.book.upperFields = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.upperKey
  split
  · exact h.plainField _ _
  rfl

#print axioms Admissible.awayCov
#print axioms Admissible.plainField
#print axioms Admissible.upperFields
end Erdos1020.Slice.Traces.Moments
