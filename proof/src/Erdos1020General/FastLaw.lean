import Erdos1020General.FastRat

/-! Correctness of the direct rational interpretation and coefficient operations. -/

namespace Erdos1020.Pocket.Fast

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

theorem atomValue (t : Code.Field) :
    (atField m r t : ℝ) = t.atVars (Wire.source m r) := by
  cases t <;> simp [atField,Code.Field.atVars,Wire.source,weight_cast]

theorem number_cast (t : Term Code.Field) :
    (number (atField m r) t : ℝ) = interpret (Wire.source m r) t := by
  unfold interpret
  induction t <;> simp [number,value,atomValue, *]

theorem arg_cast (t : Scalar) :
    (arguments m r z t : ℝ) = numeric (Wire.source m r) (Wire.area m r) z t :=
  (number_cast _).trans (formula_eq _ _ _ _)

noncomputable def evaluate (f : Key → ℝ) : Row → ℝ :=
  val (evalWord f) (fun u : ℚ => (u:ℝ))

variable (f : Key → ℝ)

theorem rules_ok : rules.Correct (evalWord f) (fun u : ℚ => (u:ℝ)) where
  add := by simp [rules]
  zero := by simp [rules]
  join a b := by
    change evalWord f (sorted (a++b)) = _
    rw [eval_sorted]
    simp [evalWord]
  times := by simp [rules]
  opposite := by simp [rules]

@[simp] theorem eval_fixed (x : ℚ) : evaluate f (fixed x) = x := by
  unfold fixed
  split
  · subst x; simp [evaluate]
  simp [evaluate,evalWord]

@[simp] theorem eval_atom (w : Word) : evaluate f (atom w) = evalWord f w := by
  simp [evaluate,atom]

@[simp] theorem eval_plus (x y : Row) :
    evaluate f (plus x y) = evaluate f x + evaluate f y :=
  (rules_ok f).toCorrect.sum _ x y

@[simp] theorem eval_mul (x y : Row) :
    evaluate f (mul x y) = evaluate f x * evaluate f y :=
  (rules_ok f).product x y

@[simp] theorem eval_neg (x : Row) : evaluate f (neg x) = -evaluate f x :=
  (rules_ok f).minus x

@[simp] theorem eval_pow (x : Row) (d : ℕ) :
    evaluate f (pow x d) = evaluate f x ^ d := by
  induction d with
  | zero => simp [pow]
  | succ d ih => rw [pow,eval_mul,ih,pow_succ]

theorem eval_inv {x y : Row} (e : inverse x = some y) :
    evaluate f y = (evaluate f x)⁻¹ := by
  unfold inverse at e
  split at e
  · cases e; simp [evaluate]
  · cases e; rw [eval_fixed]; simp [evaluate,evalWord]
  contradiction

#print axioms number_cast
#print axioms arg_cast
#print axioms rules_ok
#print axioms eval_pow
#print axioms eval_inv
end Erdos1020.Pocket.Fast
