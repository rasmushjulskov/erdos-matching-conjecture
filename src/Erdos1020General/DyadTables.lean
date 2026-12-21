import Erdos1020General.DyadLines

/-! Verify shared recurrences for the powers and the geometric factors of the two-variable series. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice Slice.Parameters

namespace Make

variable {g : Grid} {t : Site g} {a b c D E : Ball} {z : ℝ} {m r : ℕ}

def Known (t : Site g) (f : ℕ → Ball) (u : ℕ → ℝ) (n : ℕ) :=
  ∀ i < n, Contains t (f i) (u i)

variable {f : ℕ → Ball} {w : ℕ → ℝ}

theorem table_size (f : ℕ → (ℕ → Ball) → Ball) (n : ℕ) : (table f n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [table,Array.size_push,ih]

theorem ok_table {F : ℕ → (ℕ → Ball) → Ball}
    (h : ∀ i < n, ∀ b, Known t b w i → Contains t (F i b) (w i)) :
    Known t (retrieve (table F n)) w n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have u := ih (fun i hi => h i (by omega))
    intro i hi
    rw [table,retrieve,Array.getElem?_push,table_size]
    split
    · rename_i e; subst i
      exact h n (Nat.lt_succ_self n) _ u
    exact u i (by omega)

theorem ok_total (h : Known t f w n) :
    Contains t (total f n) (∑ i ∈ range n, w i) := by
  induction n with
  | zero => rw [sum_range_zero]; exact ok_zero _
  | succ n ih =>
    rw [sum_range_succ,total]
    exact (ih (fun i hi => h i (by omega))).add (h n (Nat.lt_succ_self n))

theorem ok_powers (h : Contains t a x) (n : ℕ) :
    Known t (retrieve (table (powers g a) n)) (fun i => x^i) n := by
  apply ok_table
  intro i _ b u
  cases i with
  | zero => rw [pow_zero]; exact ok_one _
  | succ i => rw [pow_succ]; exact (u i (by omega)).product h

theorem ok_geometric (h : Contains t a x) (n : ℕ) :
    Known t (retrieve (table (geometrical g (Ball.inverse g (one.sub a))) n))
      (geo x) n := by
  apply ok_table
  intro i _ b u
  cases i with
  | zero => exact ok_zero _
  | succ i => rw [geo]; exact ((ok_one t).add (u i (by omega))).div ((ok_one t).sub h)

theorem ok_list (h : Known t f w n) :
    Known t (retrieve ((List.range n).toArray.map f)) w n := by
  intro j hj
  rw [retrieve,Array.getElem?_map,List.getElem?_toArray,List.getElem?_range hj]
  exact h j hj

theorem ok_nest (h : Contains t a x) (i n : ℕ) :
    Contains t (nest g a i n) (Parameters.nest x i n) := by
  induction n generalizing i with
  | zero => exact ok_one _
  | succ n ih =>
    rw [nest,Parameters.nest]
    have w := divide (h.product (ih (i+1))) (i+1)
    rw [Nat.cast_add,Nat.cast_one] at w
    exact (ok_one t).add w

theorem ok_horner (h : Contains t a x) (i n : ℕ) (u : ∀ j, i ≤ j → j < i+n →
    Contains t (f j) (w j)) :
    Contains t (horner g a f i n) (Parameters.horner x w i n) := by
  induction n generalizing i with
  | zero => exact ok_zero _
  | succ n ih =>
    exact (u i le_rfl (by omega)).add (h.product (ih (i+1)
      fun j hj hj' => u j (by omega) (by omega)))

end Make

#print axioms Make.table_size
#print axioms Make.ok_table
#print axioms Make.ok_total
#print axioms Make.ok_powers
#print axioms Make.ok_geometric
#print axioms Make.ok_list
#print axioms Make.ok_nest
#print axioms Make.ok_horner
end Erdos1020.Dyad
