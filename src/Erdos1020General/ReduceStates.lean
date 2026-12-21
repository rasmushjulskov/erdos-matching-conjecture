import Erdos1020General.ReduceSmall

/-! Rewrite the flag states in the bases used by the plain and conditional columns. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def oneState (s : Sample) : Tag → ℝ
  | .t => upWeight m r*v.get (.moment .g s) + lowWeight m r*v.get (.moment .w s)
  | .v => v.get (.moment .g s) - v.get (.moment .w s)
  | .d => v.get (.moment .p s) - v.get (.moment .g s)
  | .q => v.get (.moment .o s) - v.get (.moment .h s)
  | a => v.get (.moment a s)

def squareState (b c : Charge) : Tag → ℝ
  | .p | .o => v.square .w b c + v.square .v b c + v.square .d b c
  | .g => v.square .w b c + v.square .v b c
  | .h => v.square .w b c
  | .q => v.square .v b c + v.square .d b c
  | .t => v.square .w b c + upWeight m r*v.square .v b c
  | a => v.square a b c

def binState (d j : ℕ) (s : Sample) : Tag → ℝ
  | .g => v.bin .p d j s - v.bin .d d j s
  | .v => v.bin .p d j s - v.bin .d d j s - v.bin .w d j s
  | .q => v.bin .o d j s - v.bin .h d j s
  | .t => upWeight m r*(v.bin .p d j s - v.bin .d d j s) + lowWeight m r*v.bin .w d j s
  | a => v.bin a d j s

def statesKey : Key → ℝ
  | .moment a (.square b c) => v.squareState b c a
  | .moment a s => v.oneState s a
  | .bin a d j s => v.binState d j s a
  | k => v.get k

def rebased := v.withKeys v.statesKey

end Book

theorem oneState_eq (u : Setup n m r) (s : Sample) (a : Tag) :
    u.book.oneState s a = u.book.get (.moment a s) := by
  cases a <;> try rfl
  all_goals
    simp only [Book.oneState,read_sample,← JointAvg.scale,← JointAvg.add,← JointAvg.sub]
    refine JointAvg.congr fun X _ Y _ => ?_
    cases s <;> simp only [Sample.expr,Tag.value,Tag.choose,Tag.lower,Score,
      Bool.false_eq_true,↓reduceIte] <;> ring

theorem squareState_eq (u : Setup n m r) (b c : Charge) (a : Tag) :
    u.book.squareState b c a = u.book.square a b c := by
  cases a <;> try rfl
  all_goals
    simp only [Book.squareState,read_square,← JointAvg.scale,← JointAvg.add]
    refine JointAvg.congr fun X _ Y _ => ?_
    simp only [Tag.value,Score,upWeight]
    ring

theorem binState_eq (u : Setup n m r) (d j : ℕ) (s : Sample) (a : Tag) :
    u.book.binState d j s a = u.book.bin a d j s := by
  cases a <;> try rfl
  all_goals
    simp only [Book.binState,read_bin,← JointAvg.scale,← JointAvg.add,← JointAvg.sub]
    refine JointAvg.congr fun X _ Y _ => ?_
    cases s <;> simp only [Sample.expr,Tag.value,Tag.choose,Tag.rank,Tag.lower,Score,
      Bool.false_eq_true,↓reduceIte] <;> ring

theorem rebased_eq (u : Setup n m r) : u.book.rebased = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  cases k <;> try rfl
  · rename_i a t
    cases t
    · exact oneState_eq _ _ _
    · exact oneState_eq _ _ _
    exact squareState_eq _ _ _ _
  exact binState_eq _ _ _ _ _

#print axioms oneState_eq
#print axioms squareState_eq
#print axioms binState_eq
#print axioms rebased_eq
end Erdos1020.Slice.Traces.Moments
