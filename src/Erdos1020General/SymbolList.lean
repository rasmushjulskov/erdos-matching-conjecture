import Erdos1020General.SymbolData
import Erdos1020General.TapeLaw

/-! Combine sparse polynomial terms without assuming any property of the sorting order. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable def val (f : K → ℝ) (g : α → ℝ) (l : Terms K α) :=
  (l.map fun o => f o.1 * g o.2).sum

variable {f : K → ℝ} {g : α → ℝ}
@[simp] theorem val_nil (f : K → ℝ) (g : α → ℝ) : val f g [] = 0 := by simp [val]
@[simp] theorem val_cons (f : K → ℝ) (g : α → ℝ) (k : K) (a : α) (l : Terms K α) :
    val f g ((k,a)::l) = f k * g a + val f g l := by simp [val]

theorem val_append (f : K → ℝ) (g : α → ℝ) (l t : Terms K α) :
    val f g (l ++ t) = val f g l + val f g t := by simp [val]

theorem val_perm {l t : Terms K α} (h : l.Perm t) : val f g l = val f g t :=
  (h.map _).sum_eq

namespace AddRules
variable [DecidableEq K] (a : AddRules K α)

structure Correct (g : α → ℝ) : Prop where
  add (u v : α) : g (a.add u v) = g u + g v
  zero (u : α) : a.zero u = true → g u = 0

variable {a} (h : a.Correct g)
include h

omit [DecidableEq K] in
theorem Correct.put (f : K → ℝ) (i : K) (x : α) (t : Terms K α) :
    val f g (a.put i x t) = f i * g x + val f g t := by
  unfold AddRules.put
  split
  · rename_i e; rw [h.zero _ e,mul_zero,zero_add]
  rfl

theorem Correct.collect (f : K → ℝ) (x : K × α) (l : Terms K α) :
    val f g (a.collect x l) = f x.1 * g x.2 + val f g l := by
  rcases x with ⟨i,u⟩
  cases l with
  | nil => exact h.put f i u []
  | cons y l =>
    rcases y with ⟨j,v⟩
    simp only [AddRules.collect]
    split
    · rename_i e; subst j
      rw [h.put,h.add,val_cons,mul_add,add_assoc]
    exact h.put f _ _ _

theorem Correct.squeeze (f : K → ℝ) (l : Terms K α) :
    val f g (a.squeeze l) = val f g l := by
  unfold AddRules.squeeze
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons,h.collect,ih]
    exact (val_cons _ _ _ _ _).symm

theorem Correct.sum (f : K → ℝ) (l t : Terms K α) :
    val f g (a.sum l t) = val f g l + val f g t := by
  unfold AddRules.sum
  split
  · rename_i e; simp at e; simp [e]
  split
  · rename_i e; simp at e; simp [e]
  rw [h.squeeze,val_perm (Sequence.merge_perm _),val_append]

end AddRules

namespace Rules
variable [DecidableEq K] (a : Rules K α)

structure Correct (f : K → ℝ) (g : α → ℝ) : Prop extends a.toAddRules.Correct g where
  join (i j : K) : f (a.join i j) = f i * f j
  times (u v : α) : g (a.times u v) = g u * g v
  opposite (u : α) : g (a.opposite u) = -g u

variable {a} (h : a.Correct f g)
include h

omit [DecidableEq K] in
theorem Correct.timesEach (x : K × α) (t : Terms K α) :
    val f g (a.timesEach x t) = (f x.1 * g x.2) * val f g t := by
  induction t with
  | nil => simp [Rules.timesEach]
  | cons y t ih =>
    rcases y with ⟨j,y⟩
    simp only [Rules.timesEach,List.map_cons,val_cons,h.join,h.times] at *
    rw [ih]
    ring

theorem Correct.product (l t : Terms K α) :
    val f g (a.product l t) = val f g l * val f g t := by
  unfold Rules.product
  rw [h.toCorrect.squeeze,val_perm (Sequence.sort_perm _ _)]
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,val_append,h.timesEach,ih,← add_mul,← val_cons]

omit [DecidableEq K] in
theorem Correct.minus (l : Terms K α) :
    val f g (a.minus l) = -val f g l := by
  induction l with
  | nil => simp [Rules.minus]
  | cons x l ih =>
    rcases x with ⟨i,w⟩
    simp only [Rules.minus,List.map_cons,val_cons,h.opposite] at *
    rw [ih]
    ring

end Rules

#print axioms AddRules.Correct.sum
#print axioms Rules.Correct.product
#print axioms Rules.Correct.minus
end Erdos1020.Symbolic
