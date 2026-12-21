import Erdos1020General.DrawTable

/-! Small rational checks for both one-block recurrences and the rounded table. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s r d : ℕ} {S : Row n} {c : Fin n → ℝ}

def entries (x : List ℚ) (d : ℕ) := x[d]?.getD 0

def rows (P : ℕ → ℚ) (v : List ℚ) (D : ℕ) : Prop :=
  entries v 0 = 1 ∧ (∀ j ∈ range (D+1), 0 ≤ entries v j) ∧
  ∀ j ∈ range D, ∑ k ∈ range (j+1), (j.choose k:ℚ)*P (k+1)*entries v (j-k) ≤ entries v (j+1)

instance (P : ℕ → ℚ) (v : List ℚ) (D : ℕ) : Decidable (rows P v D) := by
  unfold rows; infer_instance

def liftRow (v : List ℚ) (j : ℕ) : ℝ := entries v j

theorem cast_rows {P : ℕ → ℚ} {F : ℕ → ℝ} {D : ℕ} {v : List ℚ}
    (h : rows P v D) (e : ∀ j, (P j:ℝ) = F j) :
    Recurrence F (liftRow v) D := by
  refine ⟨by simp only [liftRow,h.1,Rat.cast_one],?_,?_⟩
  · intro j hj
    unfold liftRow
    exact_mod_cast h.2.1 j (mem_range.mpr (by omega))
  intro j hj
  simp only [← e,liftRow]
  exact_mod_cast h.2.2 j (mem_range.mpr hj)

structure Data where
  cap : ℚ
  variance : ℚ
  a : List ℚ
  b : List ℚ
  m : List ℚ

def Data.w (u : Data) : ℚ := 5/4*u.variance

def Data.check (u : Data) : Prop :=
  rows (fun j => if j = 1 then 0 else u.w*u.cap^(j-2)) u.a 8 ∧
  rows (fun j => u.w*u.cap^(2*j-2)) u.b 4 ∧
  (∀ j ∈ range 9, 0 ≤ entries u.m j) ∧
  (∀ j ∈ range 5, entries u.a (2*j) ≤ entries u.m (2*j) ∧ entries u.b j ≤ entries u.m (2*j)) ∧
  ∀ j ∈ range 4, entries u.m (2*j)*entries u.m (2*(j+1)) ≤ entries u.m (2*j+1)^2

instance (u : Data) : Decidable u.check := by unfold Data.check; infer_instance

def Data.table (u : Data) (h : u.check) :
    Table (u.cap:ℝ) (5/4*(u.variance:ℝ)) (liftRow u.m) where
  A := liftRow u.a
  B := liftRow u.b
  first_rows := cast_rows h.1 (by intro j; unfold first Data.w; split_ifs <;> push_cast <;> rfl)
  second_rows := cast_rows h.2.1 (by intro j; unfold second Data.w; push_cast; rfl)
  nn := by
    intro j hj
    unfold liftRow
    exact_mod_cast h.2.2.1 j (mem_range.mpr (by omega))
  even := by
    intro j hj
    unfold liftRow
    exact_mod_cast h.2.2.2.1 j (mem_range.mpr (by omega))
  odd := by
    intro j hj
    unfold liftRow
    exact_mod_cast h.2.2.2.2 j (mem_range.mpr hj)

#print axioms cast_rows
#print axioms Data.table
end Erdos1020.Slice.Traces.Draw
