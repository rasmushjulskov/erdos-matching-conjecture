import Erdos1020General.SymbolCancel

/-! Exact field arithmetic with explicit rejection of unknown divisors. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

namespace Frac
variable {s : Point} {D : Bank}

@[simp] theorem eval_numOnly (s : Point) (D : Bank) (p : P) :
    eval s D (numOnly p) = P.eval s p := by simp [eval,numOnly]

@[simp] theorem eval_nat (s : Point) (D : Bank) (n : ℕ) :
    eval s D (nat n) = n := by simp [nat]

@[simp] theorem eval_neg (s : Point) (D : Bank) (a : Frac) :
    eval s D (neg a) = -eval s D a := by simp [eval,neg,neg_div]

theorem eval_mul (h : Stable D s) (a b : Frac) :
    eval s D (mul D a b) = eval s D a * eval s D b := by
  rw [mul,eval_make h,P.eval_mul,den_append,← div_mul_div_comm]
  rfl

theorem eval_add (h : Stable D s) (a b : Frac) :
    eval s D (add D a b) = eval s D a + eval s D b := by
  unfold add
  split
  · rename_i e; simp at e; simp [eval,e]
  split
  · rename_i e; simp at e; simp [eval,e]
  split
  · rename_i e; rw [eval_make h,P.eval_plus,add_div]; simp [eval,e]
  dsimp only
  rw [eval_make h,P.eval_plus,eval_factors,eval_factors,den_append,add_div,
    mul_div_mul_right _ _ (h.nz _),separate_ok,mul_div_mul_right _ _ (h.nz _)]
  rfl

theorem eval_inverse (h : Stable D s) {a b : Frac} (e : inverse D a = some b) :
    eval s D b = (eval s D a)⁻¹ := by
  unfold inverse at e
  dsimp only at e
  split at e
  · rename_i eq; cases e
    rw [eval_make h,eval_factors,den_cons,eq,P.eval_literal,den_nil,mul_one,
      Nat.cast_one,one_mul,eval,inv_div]
  contradiction

theorem eval_zero {a : Frac} (e : a.num.isEmpty = true) : eval s D a = 0 := by
  simp at e
  simp [eval,e]

end Frac

#print axioms Frac.eval_mul
#print axioms Frac.eval_add
#print axioms Frac.eval_inverse
end Erdos1020.Symbolic
