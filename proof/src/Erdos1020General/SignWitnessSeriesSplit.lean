import Erdos1020General.SignWitnessSeriesColumns

/-! A single large linear form or a single large residual column can be
split internally. The location, length, value, norm and error of every
subsum are checked. The verifier still reads the original unsplit list. -/

namespace Erdos1020.Slice.SignWitness.Replay.Series
open Erdos1020.Dyad Erdos1020.Symbolic

def linearTerm (m : ℕ) (p : Values) (t : ℕ × ℤ) :=
  (get m p (Ball.literal 1) t.1).times t.2

def columnTerm (k : ℕ) (w : Weights) (sizes : Stream) (m : ℕ) (v : Values) (b : Bunch) :=
  (mass (get k (masses w sizes) Mass.zero) b.rows).times (get m v (Ball.literal 0) b.id)

theorem ball_associative (a b c : Ball) : (a.add b).add c = a.add (b.add c) := by
  simp only [Ball.add,Packed.add,add_assoc,Bool.and_assoc]

variable {α : Type} {a : ℕ → List α} {v : α → Ball}
    {i j k n m t : ℕ} {u : Values} {x y z : Ball}

def accumulate (v : α → Ball) (xs : List α) :=
  xs.foldr (fun q b => (v q).add b) (Ball.literal 0)

theorem accumulate_append (v : α → Ball) (xs ys : List α) :
    accumulate v (xs ++ ys) = (accumulate v xs).add (accumulate v ys) := by
  induction xs with
  | nil =>
    change accumulate v ys = (Ball.literal 0).add (accumulate v ys)
    simp [Ball.literal,Ball.add,Packed.scalar,Packed.add]
  | cons q qs ih =>
    change (v q).add (accumulate v (qs ++ ys)) =
      ((v q).add (accumulate v qs)).add (accumulate v ys)
    rw [ih,ball_associative]

def fragment (a : ℕ → List α) (v : α → Ball) (i j n : ℕ) (x : Ball) :=
  sameBall (accumulate v (((a i).drop j).take n)) x

theorem join (left : fragment a v i j n x = true) (right : fragment a v i k m y = true)
    (lo : j+n = k) (total : n+m = t) (checked : sameBall (x.add y) z = true) :
    fragment a v i j t z = true := by
  subst k t
  rw [fragment,List.take_add,List.drop_drop,accumulate_append,
    ball_eq left,ball_eq right]
  exact checked

theorem solve (e : fragment a v i 0 n (u i) = true) (bound : (a i).length ≤ n) :
    every (checkBall (fun r => accumulate v (a r)) u) i 1 = true := by
  rw [fragment,List.drop_zero,List.take_of_length_le bound] at e
  exact Bool.and_eq_true_iff.mpr ⟨e,rfl⟩

#print axioms accumulate_append
#print axioms join
#print axioms solve
end Erdos1020.Slice.SignWitness.Replay.Series
