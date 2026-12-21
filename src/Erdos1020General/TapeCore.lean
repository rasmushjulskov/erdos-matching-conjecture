import Erdos1020General.CodeArray
import Erdos1020General.CodeVariables

/-! A shared arithmetic circuit with an interpretation as the original literal syntax. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
open Erdos1020.Domains Parameters
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- Primitive inputs are the six-variable scalars and named moments.
Internal references point into previously computed lists. -/
inductive Address where
  | input (slot : ℕ)
  | ref (a b : ℕ)
  deriving Repr, DecidableEq

abbrev Step := Term Address
abbrev Script := List (List Step)
abbrev Store (α : Type) := List (List α)

structure Ops (α : Type) where
  input : ℕ → α
  arg : Scalar → α
  zero : α
  one : α
  nat : ℕ → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  neg : α → α
  pow : α → ℕ → α

def fold (a : Ops α) (v : K → α) : Term K → α
  | .atom x => v x
  | .arg s => a.arg s
  | .zero => a.zero
  | .one => a.one
  | .nat n => a.nat n
  | .add x y => a.add (fold a v x) (fold a v y)
  | .sub x y => a.sub (fold a v x) (fold a v y)
  | .mul x y => a.mul (fold a v x) (fold a v y)
  | .div x y => a.div (fold a v x) (fold a v y)
  | .neg x => a.neg (fold a v x)
  | .pow x n => a.pow (fold a v x) n

def read (a : Ops α) (e : Store α) : Address → α
  | .input i => a.input i
  | .ref i j => ((e[i]?.getD [])[j]?).getD a.zero

def run (a : Ops α) (e : Store α) (steps : List Step) :=
  steps.map (fold a (read a e))

def build (a : Ops α) : Script → Store α
  | [] => []
  | l::t =>
    let e := build a t
    run a e l :: e

/-- Only singleton columns will be used. The definition is total even if
a proposed index is not in the list. -/
def keyAt (i : ℕ) : Key := (standard.col i).head?.getD .v

def syntaxOps : Ops (Term Key) where
  input i := .atom (keyAt i)
  arg := .arg
  zero := .zero
  one := .one
  nat := .nat
  add := .add
  sub := .sub
  mul := .mul
  div := .div
  neg := .neg
  pow := .pow

def unroll (t : Term Entry) := fold syntaxOps Entry.expr t

theorem unroll_eq (s : Wire.Vars) (a : Wire.Area) (z : Region)
    (f : Key → ℝ) (t : Term Entry) :
    value (numeric s a z) f (unroll t) = Code.run s a z f t := by
  induction t <;> simp only [unroll,Code.run,fold,syntaxOps,value,Entry.atPoint] at * <;>
    first | rfl | simp_all

theorem missing (a : Ops α) (i j : ℕ) : read a [] (.ref i j) = a.zero := by
  simp [read]

#print axioms unroll_eq
#print axioms missing
end Erdos1020.Slice.Traces.Moments.Code.Tape
