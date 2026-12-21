import Erdos1020General.SymbolList

/-! Sparse integer polynomials in the six parameters and the optional difference quotient. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

structure Point extends Wire.Vars where
  g : ℝ

namespace Power

def coordinate : Code.Field → Power
  | .m => {m := 1}
  | .r => {r := 1}
  | .b => {b := 1}
  | .B => {B := 1}
  | .bt => {bt := 1}
  | .Bt => {Bt := 1}

noncomputable def atPoint (s : Point) (d : Power) :=
  s.m^d.m * s.r^d.r * s.b^d.b * s.B^d.B * s.bt^d.bt * s.Bt^d.Bt * s.g^d.g

theorem at_join (s : Point) (x y : Power) :
    atPoint s (x.join y) = atPoint s x * atPoint s y := by
  simp only [atPoint,join,pow_add]
  ring

theorem at_coordinate (s : Point) (i : Code.Field) :
    atPoint s (coordinate i) = i.atVars s.toVars := by
  cases i <;> simp [atPoint,coordinate,Code.Field.atVars]

end Power

namespace P

def variableAt (i : Code.Field) : P := [(Power.coordinate i,1)]
noncomputable def eval (s : Point) (p : P) := val (Power.atPoint s) (fun v : ℤ => (v : ℝ)) p

variable (s : Point) (p q : P)

theorem correct : rules.Correct (Power.atPoint s) (fun v : ℤ => (v : ℝ)) where
  add := by simp [rules]
  zero := by simp [rules]
  join := Power.at_join s
  times := by simp [rules]
  opposite := by simp [rules]

@[simp] theorem eval_nil : eval s [] = 0 := val_nil _ _
@[simp] theorem eval_literal (n : ℕ) : eval s (literal n) = n := by
  unfold literal
  split
  · subst n; simp
  simp [eval,Power.atPoint]

@[simp] theorem eval_atom (x : Power) (v : ℤ) :
    eval s [(x,v)] = x.atPoint s * (v : ℝ) := by simp [eval]

@[simp] theorem eval_variableAt (i : Code.Field) :
    eval s (variableAt i) = i.atVars s.toVars := by
  simp [variableAt,Power.at_coordinate]

@[simp] theorem eval_plus : eval s (plus p q) = eval s p + eval s q :=
  (correct s).toCorrect.sum _ p q

@[simp] theorem eval_neg : eval s (neg p) = -eval s p := (correct s).minus p

@[simp] theorem eval_mul : eval s (mul p q) = eval s p * eval s q := by
  unfold mul
  split
  · subst p; simp
  split
  · subst q; simp
  exact (correct s).product p q

@[simp] theorem eval_power (n : ℕ) : eval s (power p n) = (eval s p)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,eval_mul,ih,pow_succ']

end P

#print axioms Power.at_join
#print axioms P.correct
#print axioms P.eval_mul
#print axioms P.eval_power
end Erdos1020.Symbolic
