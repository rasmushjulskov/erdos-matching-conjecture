import Erdos1020General.RuleSite

/-! Power sums of label links, hits and last-mark costs, including degree zero. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def missed (l : Bool) (j : ℕ) := v.bin (siteTag l true) 1 j (.raw [])

def occupied (l bad : Bool) (j : ℕ) :=
  v.bin (siteTag l bad) 1 0 (.raw [j]) - v.bin (siteTag l bad) 1 j (.raw [])

def linked (l one : Bool) (j : ℕ) :=
  if one then outSize m r / ((level r l - 1:ℕ):ℝ) * v.occupied l false j
  else outSize m r / (level r l:ℝ) * v.bin (siteTag l false) 0 0 (.raw [j])

end Book

def Setup.linkedFn (u : Setup n m r) (l one : Bool) :=
  if one then markedLink (level r l) u.M (u.layerFn l) u.T
  else link (level r l) (u.layerFn l) u.T

def sitePower (T : Row n) (c f : Fin n → ℝ) (j : ℕ) := ∑ i ∈ T, c i^j*f i

theorem Admissible.read_missed (h : Admissible u z) (l : Bool) (j : ℕ) :
    u.book.missed l j = withMark (level r l) u.M u.T (fun i X => u.c i^j*(1-u.layerFn l X)) := by
  rw [Book.missed,h.one_mark]
  refine avg_congr fun i _ => avg_congr fun X _ => ?_
  simp only [Setup.siteFn,↓reduceIte,show monomial u.c [] = fun _ => 1 by rfl,one_mul,mul_comm]

theorem Admissible.hit_sum (h : Admissible u z) (l : Bool) (j : ℕ) :
    u.book.occupied l true j =
      sitePower u.T u.c (hitCost (level r l) u.M (u.layerFn l) u.T) j := by
  rw [Book.occupied,h.marked_sum,sitePower,hit_lin h.frame.order.disjoint (h.level_range l).1 _
    (fun i => u.c i^j)]
  rfl

theorem Admissible.link_sum (h : Admissible u z) (l one : Bool) (j : ℕ) :
    u.book.linked l one j = sitePower u.T u.c (u.linkedFn l one) j := by
  have t := (h.level_range l).1
  have b := Finset.card_pos.mpr h.frame.nonempty.2
  rw [Book.linked,h.out_size,sitePower,Setup.linkedFn]
  cases one <;> simp only [↓reduceIte,Bool.false_eq_true]
  · rw [h.no_mark,mono_single,
      sum_links (by omega : 1 ≤ level r l) b _ (fun i => u.c i^j)]
    rfl
  rw [Book.occupied,h.marked_sum,
    marked_lin h.frame.order.disjoint t b _ (fun i => u.c i^j)]
  rfl

theorem Admissible.mark_order (h : Admissible u z) (l : Bool) :
    0 ≤ u.book.q*u.book.missed l 0-u.book.missed l 1 := by
  have hdec : Decreasing (u.layerFn l) := by
    cases l
    · exact decreasing_ind h.line.shifted
    exact h.line.dec
  have e := mark_cov hdec (h.frame.ordered h.line.toPair) h.frame.order.disjoint h.frame.nonempty.1
    (level r l)
  rw [mark_lin] at e
  have a : u.book.missed l 0 = single (level r l) u.M (u.layerFn l) u.T := by
    simp only [h.read_missed,single,one_block,pow_zero,one_mul]
  rw [a,h.read_q,h.read_missed,sub_nonneg]
  simp only [pow_one]
  exact e

#print axioms Admissible.read_missed
#print axioms Admissible.hit_sum
#print axioms Admissible.link_sum
#print axioms Admissible.mark_order
end Erdos1020.Slice.Traces.Moments
