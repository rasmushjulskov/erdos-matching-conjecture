import Erdos1020General.ReduceJoint

/-! Sampling the unweighted rows at the first two mark counts. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def plainSelected (s : ℕ) (p : List ℕ) := draw s ((m+1)*(r-1)) v.volume p
def markedAverage (j : ℕ) := v.mark j / markScale n m r
def plainSingle (s j : ℕ) (p : List ℕ) :=
  Sampling.total (divide p) fun a => v.markedAverage (j+a.2.sum)*v.plainSelected (s-1) a.1

def plainKey : Key → ℝ
  | .bin .p 0 0 (.raw p) => v.plainSelected r p
  | .bin .o 0 0 (.raw p) => v.plainSelected (r-1) p
  | .bin .p 1 j (.raw p) => v.plainSingle r j p
  | .bin .o 1 j (.raw p) => v.plainSingle (r-1) j p
  | k => v.get k

def resampled := v.withKeys v.plainKey

end Book

theorem Admissible.plainSelected (h : Admissible u z) {s : ℕ} (hs : s ≤ u.T.card)
    (p : List ℕ) :
    u.book.plainSelected s p = avg (layer s u.T) (monomial u.c p) := by
  have e : u.book.volume = fun j => power u.c j u.T := funext h.volume
  rw [Book.plainSelected,e,← h.frame.pop,sample hs]

theorem Admissible.markedAverage (h : Admissible u z) (j : ℕ) :
    u.book.markedAverage j = avg u.M (fun i => u.c i^j) := by
  rw [Book.markedAverage,read_mark,powMass,K5M2.sum_eq_card_mul_avg u.M,h.frame.size,
    ← mul_assoc]
  exact mul_div_cancel_left₀ _ h.scale_pos.ne'

theorem Admissible.mark_add (h : Admissible u z) (s j : ℕ) (p : List ℕ) (f : Row n → ℝ) :
    avg u.M (fun i => avg (layer s u.T) fun X =>
      f X * (u.c i^j * monomial u.c p (insert i X))) =
    Sampling.total (divide p) (fun a =>
      u.book.markedAverage (j+a.2.sum)*avg (layer s u.T) (fun X => f X*monomial u.c a.1 X)) := by
  simp only [h.markedAverage,← avg_mul_right,← avg_total,← avg_mul_left]
  rw [avg_swap]
  refine avg_congr fun X hx => avg_congr fun i hi => ?_
  have hd := h.frame.order.disjoint.mono_right (mem_powersetCard.mp hx).1
  rw [mono_add u.c p (disjoint_left.mp hd hi),total_scale,total_scale]
  refine total_congr _ fun a _ => ?_
  rw [pow_add]
  ring

def plainTag (l : Bool) : Tag := if l then .o else .p

theorem Admissible.plainBin (h : Admissible u z) (l : Bool) {d : ℕ}
    (hd : d ≤ 1) (j : ℕ) (p : List ℕ) :
    u.book.bin (plainTag l) d j (.raw p) =
      block (level r l) d u.M (fun X =>
        markValue u.M u.c X^j * monomial u.c p X) u.T := by
  have a := (h.level_range l).1
  have b := h.frame.hm
  have e := zone_fixed h.frame.order.disjoint h.frame.all
    (by rw [h.frame.size]; omega : d ≤ min (level r l) u.M.card) (h.level_range l).2
    (fun X => markValue u.M u.c X^j * monomial u.c p X)
  rw [← e,read_bin]
  cases l <;> simp only [level,plainTag,Tag.value,one_mul,↓reduceIte,Bool.false_eq_true]
  · rw [← JointAvg.upper]
    rfl
  rw [← JointAvg.lower h.frame.within.le]
  rfl

theorem Admissible.plainNone (h : Admissible u z) (l : Bool) (p : List ℕ) :
    u.book.plainSelected (level r l) p = u.book.bin (plainTag l) 0 0 (.raw p) := by
  simp only [h.plainBin l (Nat.zero_le 1),block_zero,pow_zero,one_mul,
    h.plainSelected (h.level_range l).2]

theorem mark_identity (hd : Disjoint M T) {i : Fin n} {X : Row n}
    (hi : i ∈ M) (hx : X ⊆ T) (c : Fin n → ℝ) : markValue M c (insert i X) = c i := by
  have e : M ∩ insert i X = {i} := by
    have d := hd.mono_right hx
    ext a
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun ⟨ha,t⟩ => t.resolve_right (disjoint_left.mp d ha),
      by rintro rfl; exact ⟨hi,Or.inl rfl⟩⟩
  simp only [markValue,e,lin,sum_singleton]

theorem Admissible.plainSingle (h : Admissible u z) (l : Bool) (j : ℕ) (p : List ℕ) :
    u.book.plainSingle (level r l) j p = u.book.bin (plainTag l) 1 j (.raw p) := by
  have t := (h.level_range l).2
  have v := h.mark_add (level r l - 1) j p (fun _ => 1)
  simp only [one_mul] at v
  simp only [Book.plainSingle,h.plainSelected (by omega : level r l - 1 ≤ u.T.card),
    h.plainBin l le_rfl,one_block,← v]
  refine avg_congr fun i hi => avg_congr fun X hx => ?_
  dsimp only
  rw [mark_identity h.frame.order.disjoint hi (mem_powersetCard.mp hx).1]

theorem Admissible.resampled (h : Admissible u z) : u.book.resampled = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.plainKey
  split
  · exact h.plainNone false _
  · exact h.plainNone true _
  · exact h.plainSingle false _ _
  · exact h.plainSingle true _ _
  rfl

#print axioms Admissible.mark_add
#print axioms Admissible.plainSingle
#print axioms Admissible.resampled
end Erdos1020.Slice.Traces.Moments
