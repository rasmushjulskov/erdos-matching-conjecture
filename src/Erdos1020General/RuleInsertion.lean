import Erdos1020General.RuleSpare

/-! The six equality rows. Keep every choice of repeated factors in the product. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Setup.removed (u : Setup n m r) (priced : Bool) (p : List ℕ) (j : ℕ) :=
  JointAvg r (fun X Y => (u.H Y * u.factor priced X) * (monomial u.c p X * diff u.c X Y ^ j))

theorem remove_sum (u : Setup n m r) (hr : 1 ≤ r) (priced : Bool) (p : List ℕ) (j : ℕ) :
    u.removed priced p j =
      Sampling.total (divide p) fun a => u.slot priced a.1 (j+a.2.sum) :=
  joint_change u.c hr p j (fun X Y => u.H Y * u.factor priced X)

theorem no_price (u : Setup n m r) (p : List ℕ) :
    u.book.raw .w p = u.removed false p 0 := by
  simp only [read_raw,Tag.value,Tag.choose,Tag.lower,Setup.removed,Setup.factor,Bool.false_eq_true,
    ↓reduceIte,pow_zero,mul_one]

theorem priced_row (u : Setup n m r) (p : List ℕ) :
    u.book.field .w .U p = u.removed true p 0 := by
  rw [w_field]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [Setup.factor,↓reduceIte,pow_zero,mul_one,mul_assoc]

theorem priced_face (u : Setup n m r) (p : List ℕ) :
    u.book.field .h .U p = u.slot true p 0 := by
  rw [h_field]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [Setup.factor,↓reduceIte,pow_zero,mul_one,mul_assoc]

def Book.restored (v : Book n m r) (p : List ℕ) :=
  Sampling.total (divide p) fun a =>
    if a.2 = [] then 0 else v.insertField a.1 a.2.sum

def Book.equation (v : Book n m r) (p : List ℕ) :=
  v.field .w .U p - v.field .h .U p - 1/(r:ℝ) * v.restored p

theorem Admissible.reinstate (h : Admissible u z) (p : List ℕ) :
    u.book.field .w .U p = u.book.field .h .U p + 1/(r:ℝ) * u.book.restored p := by
  have hr := h.frame.hr
  rw [priced_row,remove_sum _ (by omega),Book.restored,
    ← empty_branch p (u.book.field .h .U),total_scale,← total_add]
  refine total_congr _ fun a _ => ?_
  rw [zero_add]
  by_cases e : a.2 = []
  · rw [e,ite_eq_left rfl,ite_eq_left rfl,priced_face,List.sum_nil,mul_zero,add_zero]
  rw [ite_eq_right e,ite_eq_right e,h.insert_field,zero_add]
  field_simp

theorem Admissible.equation (h : Admissible u z) (p : List ℕ) :
    u.book.equation p = 0 := by
  rw [Book.equation,h.reinstate]
  ring

def tests : Fin 6 → List ℕ := ![[1],[1,1],[1,1,1],[1,2],[2],[3]]

theorem Admissible.equations (h : Admissible u z) (i : Fin 6) :
    u.book.equation (tests i) = 0 := h.equation _

def Book.deletion (v : Book n m r) (priced : Bool) (p : List ℕ) (j : ℕ) :=
  if j = 0 then (if priced then v.field .w .U p else v.raw .w p)
  else Sampling.total (divide p) (fun a =>
    if priced then v.insertField a.1 (j+a.2.sum) else v.insertRaw a.1 (j+a.2.sum))

theorem Admissible.deletion (h : Admissible u z) (priced : Bool) (p : List ℕ) (j : ℕ) :
    u.book.deletion priced p j = (if j=0 then (1:ℝ) else r) * u.removed priced p j := by
  have hr := h.frame.hr
  rw [Book.deletion]
  by_cases e : j = 0
  · subst j
    cases priced <;> simp only [Bool.false_eq_true,↓reduceIte,one_mul,no_price,priced_row]
  rw [ite_eq_right e,ite_eq_right e,remove_sum _ (by omega),total_scale]
  refine total_congr _ fun a _ => ?_
  cases priced
  · exact h.insert_raw _ _
  exact h.insert_field _ _

#print axioms Admissible.reinstate
#print axioms Admissible.equations
#print axioms Admissible.deletion
end Erdos1020.Slice.Traces.Moments
