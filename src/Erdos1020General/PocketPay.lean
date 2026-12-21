import Erdos1020General.PocketBlock

/-! A strictly negative constant after exact cancellation rules out a moment table. -/

namespace Erdos1020.Pocket

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

def add : AddRules ℕ ℚ where
  le i j := decide (i ≤ j)
  add a b := a+b
  zero a := decide (a = 0)

theorem add_ok : add.Correct (fun q : ℚ => (q:ℝ)) where
  add := by simp [add]
  zero := by simp [add]

def combine (w : Orders) (t : List Vector) : Vector :=
  (w.zip t).flatMap fun a => a.2.map fun b => (b.1, a.1.2 * b.2)

def finish (w : Orders) (t : List Vector) : Vector :=
  add.squeeze (Sequence.sort (combine w t) fun a b => decide (a.1 ≤ b.1))

theorem finish_ok (w : Orders) (t : List Vector) (f : ℕ → ℝ) :
    dot f (finish w t) = dot f (combine w t) := by
  unfold dot finish
  rw [show ∀ x : Vector, (List.map (fun v => f v.1 * (v.2:ℝ)) x).sum =
        val f (fun q : ℚ => (q:ℝ)) x from fun _ => rfl,
      add_ok.squeeze,val_perm (Sequence.sort_perm _ _)]
  rfl

theorem weighted (x : ℤ) (l : Vector) (f : ℕ → ℝ) :
    dot f (l.map fun b => (b.1, x * b.2)) = (x:ℝ) * dot f l := by
  induction l with
  | nil => simp [dot]
  | cons a l ih =>
    simp only [dot,List.map_cons,List.sum_cons,Rat.cast_mul,Rat.cast_intCast] at *
    rw [ih]
    ring

def Reads (m r : ℕ) (z : Region) (c : List ℕ) (w : Orders) (l : List Vector) :=
  List.Forall₂ (fun i v => read m r z c i.1 = some v) w l

theorem balance {w : Orders} {l : List Vector} {a : ℕ → ℝ}
    {f : Key → ℝ} {c : List ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (e : Align a 0 (program m r z f)) (q : Reads m r z c w l) :
    dot (restriction m z f c) (combine w l) = total a w := by
  induction q with
  | nil => simp [combine,total,dot]
  | @cons i v w l h _ ih =>
    have g := e _ _ (read_ok hm hr h f)
    rw [Nat.zero_add] at g
    simp only [combine,List.zip_cons_cons,List.flatMap_cons] at ih ⊢
    rw [show ∀ p : ℕ → ℝ, ∀ b t : Vector, dot p (b++t) = dot p b + dot p t
        from fun p b t => val_append p (fun x : ℚ => (x:ℝ)) b t,
      weighted,ih]
    simp [total,g]

def good (m : ℕ) (z : Region) (fs : List Factor) :=
  fs.all (Factor.good (starts 6 (shapes (m+1) z)))

theorem excludes {u : Setup ((m+1)*r-1) m r}
    {fs : List Factor} {l : List Vector} {p : ℚ} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (q : Reads m r z (cols m) (orders fs) l) (v : good m z fs = true)
    (e : finish (orders fs) l = [(0,p)]) (s : p < 0) : ¬ Admissible u z := by
  intro h
  obtain ⟨a,ok,b⟩ := attached hm hr h
  have t := nonneg ok (l := fs) v
  rw [← balance hm hr b q,← finish_ok,e] at t
  have one : restriction m z u.book.get (cols m) 0 = 1 :=
    Dyad.constant_one u z
  simp [dot,one] at t
  exact s.not_ge t

#print axioms finish_ok
#print axioms balance
#print axioms excludes
end Erdos1020.Pocket
