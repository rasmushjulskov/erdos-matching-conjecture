import Erdos1020General.SymbolPowers

/-! Check each proposed polynomial cancellation by exact multiplication. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

namespace P

theorem quotient_ok {p q a : P} (h : quotient p q = some a) (s : Point) :
    eval s a * eval s q = eval s p := by
  unfold quotient at h
  split at h
  · contradiction
  split at h
  · rename_i e; cases h; rw [← eval_mul,e]
  contradiction

end P

def Stable (D : Bank) (s : Point) := ∀ j, P.eval s (entry D j) ≠ 0

noncomputable def den (s : Point) (D : Bank) (l : List ℕ) :=
  (l.map fun i => P.eval s (entry D i)).prod

variable {s : Point} {D : Bank}

@[simp] theorem den_nil (s : Point) (D : Bank) : den s D [] = 1 := by simp [den]

@[simp] theorem den_cons (s : Point) (D : Bank) (i : ℕ) (l : List ℕ) :
    den s D (i::l) = P.eval s (entry D i) * den s D l := by simp [den]

@[simp] theorem den_append (s : Point) (D : Bank) (l t : List ℕ) :
    den s D (l++t) = den s D l * den s D t := by simp [den]

theorem den_perm {l t : List ℕ} (h : l.Perm t) : den s D l = den s D t :=
  (h.map _).prod_eq

theorem Stable.nz (h : Stable D s) (l : List ℕ) : den s D l ≠ 0 := by
  induction l with
  | nil => simp
  | cons i l ih => rw [den_cons]; exact mul_ne_zero (h _) ih

@[simp] theorem eval_factors (s : Point) (D : Bank) (p : P) (l : List ℕ) :
    P.eval s (byFactors D p l) = P.eval s p * den s D l := by
  induction l generalizing p with
  | nil => simp [byFactors]
  | cons i l ih => rw [byFactors,ih,P.eval_mul,den_cons,mul_assoc]

#print axioms P.quotient_ok
#print axioms Stable.nz
#print axioms eval_factors
end Erdos1020.Symbolic
