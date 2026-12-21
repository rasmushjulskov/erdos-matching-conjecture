import Erdos1020General.SymbolDivide

/-! Normalize fractions and align the two denominators of a sum. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

namespace Frac
variable {D : Bank} {s : Point}

noncomputable def eval (s : Point) (D : Bank) (a : Frac) :=
  P.eval s a.num / den s D a.ds

theorem eval_reduce (h : Stable D s) (p : P) (t : List ℕ) :
    eval s D (reduce D p t) = P.eval s p / den s D t := by
  induction t generalizing p with
  | nil => rfl
  | cons i t ih =>
    rw [reduce,den_cons]
    split
    · rename_i e; simp at e; simp [e,eval]
    split
    · rename_i a ha
      rw [ih,← P.quotient_ok ha s]
      field_simp [h i,h.nz t]
    · change P.eval s (reduce D p t).num / den s D (i::(reduce D p t).ds) = _
      rw [den_cons,mul_comm,← div_div]
      have a := ih p
      unfold eval at a
      rw [a,div_div,mul_comm]

theorem eval_make (h : Stable D s) (p : P) (t : List ℕ) :
    eval s D (make D p t) = P.eval s p / den s D t := by
  unfold make eval
  dsimp only
  rw [den_perm (Sequence.sort_perm _ _)]
  exact eval_reduce h p t

theorem separate_ok (s : Point) (D : Bank) (d e : List ℕ) :
    den s D d * den s D (separate d e).1 =
      den s D e * den s D (separate d e).2 := by
  induction d generalizing e with
  | nil => simp [separate]
  | cons i d ih =>
    rw [separate,den_cons]
    split
    · rename_i hi
      rw [mul_assoc,ih,den_perm (List.perm_cons_erase hi),den_cons,mul_assoc]
    · dsimp only
      rw [den_cons,mul_assoc,ih]
      ring

end Frac

#print axioms Frac.eval_reduce
#print axioms Frac.eval_make
#print axioms Frac.separate_ok
end Erdos1020.Symbolic
