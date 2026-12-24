import Erdos1020General.SignWitnessDyadLiteral

/-! Check the forward tables and backwards recurrences in the corner
program. The array fallback and the direction of indexing match the
executable definitions, even at their boundary indices. -/

namespace Erdos1020.Slice.SignWitness.Replay.Series
open Erdos1020.Dyad

abbrev Rule := ℕ → Values → Ball
abbrev Backwards := ℕ → Ball → Ball
variable {n i : ℕ} {a : Rule} {v u : Values} {g : Grid} {x : Ball}

def atRow (a : Rule) (v : Values) (i : ℕ) :=
  sameBall (a i (get i v (Ball.literal 1))) (v i)

theorem table_eq (h : every (atRow a v) 0 n = true) : Make.table a n = vec n v := by
  suffices ∀ m ≤ n, Make.table a m = vec m v from this n le_rfl
  intro m
  induction m with
  | zero => intro; simp [Make.table,vec]
  | succ m ih =>
    intro hm
    have e : a m (get m v (Ball.literal 1)) = v m := ball_eq (every_at h hm)
    rw [Make.table,ih (by omega),read_vec,e,vec_push]

def back (step : Backwards) (v : Values) (i : ℕ) :=
  sameBall (step i (v (i+1))) (v i)

theorem reverse_eq {step : Backwards} {seed : Ball} (f : ℕ → ℕ → Ball)
    (start : ∀ i, f i 0 = seed)
    (next : ∀ i n, f i (n+1) = step i (f (i+1) n))
    (endValue : seed = v (i+n)) (ok : every (back step v) i n = true) :
    f i n = v i := by
  induction n generalizing i with
  | zero => rw [start]; exact endValue
  | succ n ih =>
    rw [every,List.range'_succ,List.all_cons,Bool.and_eq_true] at ok
    have stepOK : step i (v (i+1)) = v i := ball_eq ok.1
    rw [next,ih (by rw [show i+1+n = i+(n+1) by omega]; exact endValue) ok.2,stepOK]

def polynomial (g : Grid) (x : Ball) (u : Values) (i : ℕ) (q : Ball) :=
  (u i).add (Make.mul g x q)

def exponential (g : Grid) (x : Ball) (i : ℕ) (q : Ball) :=
  Make.one.add (Make.mul g (Make.mul g x q) (Make.reci (i+1)))

theorem horner_eq (endValue : Make.zero = v (i+n))
    (ok : every (back (polynomial g x u) v) i n = true) :
    Make.horner g x u i n = v i :=
  reverse_eq (Make.horner g x u) (fun _ => rfl) (fun _ _ => rfl) endValue ok

theorem nest_eq (endValue : Make.one = v (i+n))
    (ok : every (back (exponential g x) v) i n = true) :
    Make.nest g x i n = v i :=
  reverse_eq (Make.nest g x) (fun _ => rfl) (fun _ _ => rfl) endValue ok

#print axioms table_eq
#print axioms reverse_eq
#print axioms horner_eq
#print axioms nest_eq
end Erdos1020.Slice.SignWitness.Replay.Series
