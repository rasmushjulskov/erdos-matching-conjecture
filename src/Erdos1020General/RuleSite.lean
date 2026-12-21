import Erdos1020General.RuleRefusal

/-! Read a zeroth or first mark bin as a uniform row of the relevant exterior size. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def level (r : ℕ) (l : Bool) := if l then r-1 else r
def siteTag (l bad : Bool) : Tag :=
  if l then (if bad then .q else .h) else (if bad then .d else .g)

def Setup.layerFn (u : Setup n m r) (l : Bool) := if l then u.H else ind u.G

def Setup.siteFn (u : Setup n m r) (l bad : Bool) (X : Row n) :=
  if bad then 1-u.layerFn l X else u.layerFn l X

def outSize (m r : ℕ) := ((m:ℝ)+1)*(r-1)

theorem Admissible.out_size (h : Admissible u z) : outSize m r = u.T.card := by
  have hr := h.frame.hr
  rw [h.frame.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  rfl

theorem Admissible.level_range (h : Admissible u z) (l : Bool) :
    2 ≤ level r l ∧ level r l ≤ u.T.card := by
  have a := h.frame.hr
  have b := h.frame.room
  cases l <;> simp only [Moments.level,↓reduceIte,Bool.false_eq_true] <;> omega

theorem Admissible.read_site (h : Admissible u z) (l bad : Bool) {d : ℕ}
    (hd : d ≤ 1) (j : ℕ) (p : List ℕ) :
    u.book.bin (siteTag l bad) d j (.raw p) =
      block (level r l) d u.M (fun X =>
        u.siteFn l bad X * (markValue u.M u.c X^j * monomial u.c p X)) u.T := by
  have a := (h.level_range l).1
  have b := h.frame.hm
  have e := zone_fixed h.frame.order.disjoint h.frame.all
    (by rw [h.frame.size]; omega : d ≤ min (level r l) u.M.card) (h.level_range l).2
    (fun X => u.siteFn l bad X * (markValue u.M u.c X^j * monomial u.c p X))
  rw [← e,read_bin]
  cases l <;> simp only [level,↓reduceIte,Bool.false_eq_true]
  · rw [← JointAvg.upper]
    cases bad <;> rfl
  rw [← JointAvg.lower h.frame.within.le]
  cases bad <;> rfl

theorem Admissible.no_mark (h : Admissible u z) (l bad : Bool) (p : List ℕ) :
    u.book.bin (siteTag l bad) 0 0 (.raw p) =
      avg (layer (level r l) u.T) (fun X => u.siteFn l bad X * monomial u.c p X) := by
  simp only [h.read_site l bad (Nat.zero_le 1),block_zero,pow_zero,one_mul]

theorem Admissible.one_mark (h : Admissible u z) (l bad : Bool) (j : ℕ) (p : List ℕ) :
    u.book.bin (siteTag l bad) 1 j (.raw p) =
      withMark (level r l) u.M u.T (fun i X =>
        u.siteFn l bad X * (u.c i^j * monomial u.c p X)) := by
  rw [h.read_site l bad le_rfl,one_block]
  refine avg_congr fun i hi => avg_congr fun X hx => ?_
  have e : u.M ∩ insert i X = {i} := by
    have d := h.frame.order.disjoint.mono_right (mem_powersetCard.mp hx).1
    ext a
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun ⟨ha,t⟩ => t.resolve_right (disjoint_left.mp d ha),
      by rintro rfl; exact ⟨hi,Or.inl rfl⟩⟩
  simp only [markValue,e,lin,sum_singleton]

theorem Admissible.marked_sum (h : Admissible u z) (l bad : Bool) (j : ℕ) :
    u.book.bin (siteTag l bad) 1 0 (.raw [j]) - u.book.bin (siteTag l bad) 1 j (.raw []) =
      withMark (level r l) u.M u.T
        (fun i X => u.siteFn l bad X * (power u.c j X-u.c i^j)) := by
  simp only [h.one_mark,mono_single,show monomial u.c [] = fun _ => 1 by rfl,
    pow_zero,one_mul,mul_one,withMark,mul_sub,avg_sub]

#print axioms Admissible.read_site
#print axioms Admissible.one_mark
#print axioms Admissible.marked_sum
end Erdos1020.Slice.Traces.Moments
