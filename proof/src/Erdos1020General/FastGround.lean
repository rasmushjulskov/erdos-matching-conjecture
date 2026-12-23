import Erdos1020General.FastLaw

/-! Interpretation of every row as a rational combination of moment words. -/

namespace Erdos1020.Pocket.Fast

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

def Holds (f : Key → ℝ) (u : Maybe) (x : ℝ) :=
  ∀ p : Row, u = some p → evaluate f p = x

variable {f : Key → ℝ} {a b : Maybe} {x y : ℝ}

theorem maps {g : Row → Row} {t : ℝ → ℝ} (u : Holds f a x)
    (e : ∀ p, evaluate f (g p) = t (evaluate f p)) :
    Holds f (a.map g) (t x) := by
  intro l h
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [e,u p hp]

theorem pairs {g : Row → Row → Row} {t : ℝ → ℝ → ℝ} (u : Holds f a x) (v : Holds f b y)
    (e : ∀ p q, evaluate f (g p q) = t (evaluate f p) (evaluate f q)) :
    Holds f (combine g a b) (t x y) := by
  intro l h
  obtain ⟨p,hp,w⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp w
  rw [e,u p hp,v q hq]

theorem inv (u : Holds f a x) : Holds f (a.bind inverse) x⁻¹ := by
  intro l h
  obtain ⟨p,hp,w⟩ := Option.bind_eq_some_iff.mp h
  rw [eval_inv f w,u p hp]

theorem valid (m r : ℕ) (z : Region) (f : Key → ℝ) :
    Tape.Sound (ops m r z) (Holds f) (numeric (Wire.source m r) (Wire.area m r) z) f where
  input i := by simp [ops,Holds,evalWord]
  arg i := by simp [ops,Holds,arg_cast]
  zero := by simp [ops,Holds,evaluate]
  one := by simp [ops,Holds]
  nat n := by simp [ops,Holds]
  add a b := pairs (t := (·+·)) a b (eval_plus f)
  sub a b := by
    rw [sub_eq_add_neg]
    exact pairs (t := (·+·)) a (maps (t := Neg.neg) b (eval_neg f)) (eval_plus f)
  mul a b := pairs (t := (·*·)) a b (eval_mul f)
  div a b := by
    rw [div_eq_mul_inv]
    exact pairs (t := (·*·)) a (inv b) (eval_mul f)
  neg a := maps (t := Neg.neg) a (eval_neg f)
  pow n a := maps (t := (·^n)) a (fun p => eval_pow f p n)

theorem col_ok (f : Key → ℝ) (i : ℕ) :
    Holds f (col m z i) (coordinate m z f i) := by
  simp only [col,Holds,Option.some.injEq,forall_eq' ,eval_atom,eval_sorted]
  simp [coordinate,← at_decode,decode,evalWord,Function.comp_def]

theorem rows_ok (m r : ℕ) (z : Region) (f : Key → ℝ) :
    List.Forall₂ (Holds f) (rows m r z) (program m r z f) :=
  Tape.matrix_ok (valid m r z f) (col_ok f)

#print axioms valid
#print axioms col_ok
#print axioms rows_ok
end Erdos1020.Pocket.Fast
