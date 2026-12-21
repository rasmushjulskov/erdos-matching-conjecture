import Erdos1020General.ReduceUnused

/-! Restore the deleted mark or exterior point in a conditional upper-row moment. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def return0 (p : List ℕ) :=
  Sampling.total (divide p) fun a =>
    (v.volume a.2.sum * v.bin .h 0 0 (.raw a.1) -
      v.bin .h 0 0 (.raw (a.2.sum :: a.1))) / (outSize m r - (↑(r-1:ℕ):ℝ))

def fromMark (j : ℕ) (p : List ℕ) :=
  Sampling.total (divide p) fun a =>
    v.markedAverage (j+a.2.sum) * v.bin .h 0 0 (.raw a.1)

def fromTail (j : ℕ) (p : List ℕ) :=
  Sampling.total (divide p) fun a =>
    (v.volume a.2.sum * v.bin .h 1 j (.raw a.1) -
      v.bin .h 1 j (.raw (a.2.sum :: a.1)) + v.bin .h 1 (j+a.2.sum) (.raw a.1)) /
        (outSize m r - (↑(r-1-1:ℕ):ℝ))

def return1 (j : ℕ) (p : List ℕ) :=
  (1/(r:ℝ))*v.fromMark j p + (1-1/(r:ℝ))*v.fromTail j p

def insertKey : Key → ℝ
  | .bin .w 0 0 (.raw p) => v.return0 p
  | .bin .w 1 j (.raw p) => v.return1 j p
  | k => v.get k

def binnedLift := v.withKeys v.insertKey

end Book

theorem Admissible.return0 (h : Admissible u z) (p : List ℕ) :
    u.book.return0 p = u.book.bin .w 0 0 (.raw p) := by
  rw [h.liftEmpty,Book.return0]
  have e := h.no_mark true false
  change ∀ q, u.book.bin .h 0 0 (.raw q) =
    avg (layer (r-1) u.T) (fun X => u.H X * monomial u.c q X) at e
  simp only [e,h.out_size,div_eq_inv_mul,← avg_mul_left,← avg_sub,← avg_total]
  refine avg_congr fun Y hy => ?_
  rw [avg_mul_left,unused_free hy,total_scale]
  refine total_congr _ fun a _ => ?_
  simp only [mono_cons,h.volume,power]
  ring

theorem Admissible.fromMark (h : Admissible u z) (j : ℕ) (p : List ℕ) :
    u.book.fromMark j p =
      avg u.M (fun i => avg (layer (r-1) u.T) fun X =>
        u.H X * (u.c i^j * monomial u.c p (insert i X))) := by
  rw [h.mark_add,Book.fromMark]
  refine total_congr _ fun a _ => ?_
  rw [show u.book.bin .h 0 0 (.raw a.1) = _ from h.no_mark true false a.1]
  rfl

theorem Admissible.fromTail (h : Admissible u z) (j : ℕ) (p : List ℕ) :
    u.book.fromTail j p =
      avg u.M (fun i => avg (layer (r-1-1) u.T)
        (fun Y => avg (u.T \ Y) (fun a =>
          u.H (insert i Y) * (u.c i^j * monomial u.c p (insert a (insert i Y)))))) := by
  have e := h.one_mark true false
  change ∀ j q, u.book.bin .h 1 j (.raw q) =
    withMark (r-1) u.M u.T (fun i X => u.H X * (u.c i^j * monomial u.c q X)) at e
  simp only [Book.fromTail,e,withMark,h.out_size,div_eq_inv_mul,← avg_mul_left,← avg_sub,
    ← avg_add,← avg_total]
  refine avg_congr fun i hi => avg_congr fun Y hy => ?_
  rw [avg_mul_left,avg_mul_left,unused_one (disjoint_left.mp h.frame.order.disjoint hi) hy,
    total_scale,total_scale]
  refine total_congr _ fun a _ => ?_
  simp only [mono_cons,h.volume,power,pow_add]
  ring

theorem Admissible.return1 (h : Admissible u z) (j : ℕ) (p : List ℕ) :
    u.book.return1 j p = u.book.bin .w 1 j (.raw p) := by
  have a := h.frame.hr
  have b := h.frame.room
  rw [Book.return1,h.liftSingle,h.fromMark,h.fromTail]
  unfold nested
  simp only [← avg_mul_right]
  exact (single_pair (by omega : 2 ≤ r) (by omega : r-1 ≤ u.T.card)
    h.frame.order.disjoint (fun i X Y => u.H Y * (u.c i^j * monomial u.c p X))).symm

theorem Admissible.binnedLift (h : Admissible u z) : u.book.binnedLift = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.insertKey
  split
  · exact h.return0 _
  · exact h.return1 _ _
  rfl

#print axioms Admissible.return0
#print axioms Admissible.fromTail
#print axioms Admissible.return1
#print axioms Admissible.binnedLift
end Erdos1020.Slice.Traces.Moments
