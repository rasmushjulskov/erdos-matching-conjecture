import Erdos1020General.TapeCore

/-! Correctness of evaluation with shared intermediate expressions. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
open Erdos1020.Domains Parameters
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- A numerical operation may return a whole enclosure.
The relation records what the computed element controls. -/
structure Sound (A : Ops α) (R : α → ℝ → Prop)
    (s : Scalar → ℝ) (f : Key → ℝ) : Prop where
  input (i : ℕ) : R (A.input i) (f (keyAt i))
  arg (i : Scalar) : R (A.arg i) (s i)
  zero : R A.zero 0
  one : R A.one 1
  nat (n : ℕ) : R (A.nat n) n
  add {u v x y} : R u x → R v y → R (A.add u v) (x+y)
  sub {u v x y} : R u x → R v y → R (A.sub u v) (x-y)
  mul {u v x y} : R u x → R v y → R (A.mul u v) (x*y)
  div {u v x y} : R u x → R v y → R (A.div u v) (x/y)
  neg {u x} : R u x → R (A.neg u) (-x)
  pow {u x} (d : ℕ) : R u x → R (A.pow u d) (x^d)

variable {A : Ops α} {R : α → ℝ → Prop} {s : Scalar → ℝ} {f : Key → ℝ}

/-- Positions beyond the end of the list are assigned the stated default. -/
theorem readAt {a : α} {b : β} {l : List α} {t : List β} {P : α → β → Prop}
    (h : List.Forall₂ P l t) (e : P a b) (i : ℕ) :
    P (l[i]?.getD a) (t[i]?.getD b) := by
  induction h generalizing i with
  | nil => simpa using e
  | cons g _ ih =>
    cases i with
    | zero => exact g
    | succ i => exact ih i

theorem maps {P : α → β → Prop} {u : K → α} {v : K → β}
    (h : ∀ i, P (u i) (v i)) (l : List K) :
    List.Forall₂ P (l.map u) (l.map v) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact .cons (h i) ih

namespace Sound

variable (h : Sound A R s f)
include h

theorem single {u : K → α} {v : K → ℝ}
    (w : ∀ i, R (u i) (v i)) (t : Term K) :
    R (fold A u t) (value s v t) := by
  induction t with
  | atom i => exact w i
  | arg i => exact h.arg i
  | zero => exact h.zero
  | one => exact h.one
  | nat n => exact h.nat n
  | add _ _ p q => exact h.add p q
  | sub _ _ p q => exact h.sub p q
  | mul _ _ p q => exact h.mul p q
  | div _ _ p q => exact h.div p q
  | neg _ p => exact h.neg p
  | pow _ n p => exact h.pow n p

theorem pair {u : K → α} {v : K → Term Key}
    (w : ∀ i, R (u i) (value s f (v i))) (t : Term K) :
    R (fold A u t) (value s f (fold syntaxOps v t)) := by
  induction t with
  | atom i => exact w i
  | arg i => exact h.arg i
  | zero => exact h.zero
  | one => exact h.one
  | nat n => exact h.nat n
  | add _ _ p q => exact h.add p q
  | sub _ _ p q => exact h.sub p q
  | mul _ _ p q => exact h.mul p q
  | div _ _ p q => exact h.div p q
  | neg _ p => exact h.neg p
  | pow _ n p => exact h.pow n p

theorem step {u : Store α} {v : Store (Term Key)}
    (w : List.Forall₂ (List.Forall₂ fun x y => R x (value s f y)) u v)
    (l : List Step) :
    List.Forall₂ (fun x y => R x (value s f y)) (run A u l) (run syntaxOps v l) := by
  apply maps
  intro i
  apply h.pair
  intro a
  cases a with
  | input i => exact h.input i
  | ref i j => exact readAt (readAt w .nil i) (show R A.zero (value s f .zero) from h.zero) j

theorem all (t : Script) :
    List.Forall₂ (List.Forall₂ fun x y => R x (value s f y)) (build A t)
      (build syntaxOps t) := by
  induction t with
  | nil => exact .nil
  | cons l t ih => exact .cons (h.step ih l) ih

end Sound

theorem compiled {a : Wire.Area} {v : Wire.Vars} {l : List Step} {t : Script}
    {xs : List (Term Entry)} (h : Sound A R (numeric v a z) f)
    (ok : run syntaxOps (build syntaxOps t) l = xs.map unroll) :
    List.Forall₂ R (run A (build A t) l) (xs.map (Code.run v a z f)) := by
  have g := h.step (h.all t) l
  rw [ok] at g
  have tr : ∀ (u : List α) (w : List (Term Key)),
      List.Forall₂ (fun x y => R x (value (numeric v a z) f y)) u w →
      List.Forall₂ R u (w.map (value (numeric v a z) f)) := by
    intro u w hw
    induction hw with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih
  have p := tr _ _ g
  simpa only [List.map_map,Function.comp_def,unroll_eq] using p

#print axioms Sound.single
#print axioms Sound.all
#print axioms compiled
end Erdos1020.Slice.Traces.Moments.Code.Tape
