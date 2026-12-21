import Erdos1020General.SymbolGates

/-! Collect moment words and their rational coefficients, with partial scalar inversion. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable def evalWord (f : Key → ℝ) (w : Word) :=
  (w.map (fun i => f (Tape.keyAt i))).prod

theorem eval_sorted (f : Key → ℝ) (w : Word) :
    evalWord f (sorted w) = evalWord f w :=
  ((Sequence.sort_perm _ _).map _).prod_eq

namespace Form

noncomputable def eval (s : Point) (D : Bank) (f : Key → ℝ) :=
  val (evalWord f) (Frac.eval s D)

variable {s : Point} {D : Bank} (f : Key → ℝ)

theorem correct (h : Stable D s) : (rules D).Correct (evalWord f) (Frac.eval s D) where
  add := Frac.eval_add h
  zero _ := Frac.eval_zero
  join i j := by
    change evalWord f (sorted (i++j)) = _
    rw [eval_sorted]
    simp [evalWord]
  times := Frac.eval_mul h
  opposite := Frac.eval_neg s D

@[simp] theorem eval_fixed (s : Point) (D : Bank) (x : Frac) :
    eval s D f (fixed x) = Frac.eval s D x := by
  unfold fixed
  split
  · rename_i e; rw [Frac.eval_zero e]; exact val_nil _ _
  rw [eval,val_cons,val_nil]
  simp [evalWord]

@[simp] theorem eval_atom (s : Point) (D : Bank) (w : Word) :
    eval s D f (atom w) = evalWord f w := by simp [atom,eval]

theorem eval_plus (h : Stable D s) (l t : Form) :
    eval s D f (plus D l t) = eval s D f l + eval s D f t :=
  (correct f h).toCorrect.sum _ l t

theorem eval_neg (h : Stable D s) (l : Form) :
    eval s D f (neg D l) = -eval s D f l := (correct f h).minus l

theorem eval_prod (h : Stable D s) (l t : Form) :
    eval s D f (prod D l t) = eval s D f l * eval s D f t :=
  (correct f h).product l t

theorem eval_power (h : Stable D s) (l : Form) (n : ℕ) :
    eval s D f (power D l n) = (eval s D f l)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,eval_prod f h,ih,pow_succ]

theorem eval_inverse (h : Stable D s) {l t : Form} (ok : inverse D l = some t) :
    eval s D f t = (eval s D f l)⁻¹ := by
  unfold inverse at ok
  split at ok
  · obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [eval_fixed,Frac.eval_inverse h e]
    simp [eval,evalWord]
  contradiction

end Form

#print axioms Form.correct
#print axioms Form.eval_power
#print axioms Form.eval_inverse
end Erdos1020.Symbolic
