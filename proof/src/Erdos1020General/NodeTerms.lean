import Erdos1020General.NodeGoal

/-! Reciprocal paths on a finite grid and their endpoint recurrence. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

def Good (xs : List ℝ) : Prop := ∀ x ∈ xs, p.Safe x

@[simp] theorem empty : p.Good [] := by simp [Good]
@[simp] theorem cons : p.Good (x::xs) ↔ p.Safe x ∧ p.Good xs := by
  simp [Good]

theorem term_zero (x : ℝ) (xs : List ℝ) :
    p.term 0 (x::xs) = p.term 0 xs/(x+p.a) := by
  rw [term]
  simp [base]
theorem term_step (i : ℕ) (x : ℝ) (xs : List ℝ) :
    p.term (i+1) (x::xs) = (p.term (i+1) xs+p.step i*p.term i (x::xs))/(x+p.base (i+1)) := by
  rw [term]
theorem first (h : p.Safe x) (xs : List ℝ) :
    (x+p.a)*p.term 0 (x::xs) = p.term 0 xs := by
  rw [term_zero,mul_div_cancel₀ _ (show x+p.a ≠ 0 from h.ne')]
theorem rec_step (i : ℕ) (h : p.Safe x) (xs : List ℝ) :
    (x+p.base (i+1))*p.term (i+1) (x::xs) = p.term (i+1) xs+p.step i*p.term i (x::xs) := by
  rw [term_step,mul_div_cancel₀ _ (h.den _).ne']

theorem nonneg (i : ℕ) (h : p.Good xs) : 0 ≤ p.term i xs := by
  induction i generalizing xs with
  | zero =>
    induction xs with
    | nil => rw [term]; exact zero_le_one
    | cons x xs ih =>
      rw [cons] at h
      rw [term_zero]
      exact div_nonneg (ih h.2) h.1.le
  | succ i prev =>
    induction xs with
    | nil => rw [term]
    | cons x xs ih =>
      have f := prev h
      rw [cons] at h
      rw [term_step]
      exact div_nonneg (add_nonneg (ih h.2) (mul_nonneg (p.sp i).le f)) (h.1.den _).le

theorem positive (h : p.Good xs) : 0 < p.term 0 xs := by
  induction xs with
  | nil => rw [term]; exact zero_lt_one
  | cons x xs ih =>
    rw [cons] at h
    rw [term_zero]
    exact div_pos (ih h.2) h.1

theorem dd_pos (n : ℕ) (h : p.Good xs) : 0 < p.dd n xs :=
  (p.positive h).trans_le (single_le_sum (f := fun i => p.term i xs)
    (fun i _ => p.nonneg i h) (mem_range.mpr (Nat.zero_lt_succ n)))

theorem phi_pos (n : ℕ) (h : p.Safe u) : 0 < p.phi n u := p.dd_pos n (by simp [h])

end Data

#print axioms Data.rec_step
#print axioms Data.dd_pos
#print axioms Data.phi_pos
end Erdos1020.Slice.Traces.Peak.Nodes
