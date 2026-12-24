import Erdos1020General.NodeDifferences

/-! Appending a node bounds a reciprocal factor. Prepending larger arguments preserves weighted inequalities. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

theorem shield (i : ℕ) (h : p.Good xs) (a : p.Safe x) :
    p.term i xs ≤ (x+p.a)*p.term i (xs++[x]) := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => exact (p.first a []).symm.le
    | succ i =>
      have t := mul_nonneg (show 0 ≤ x+p.a from a.le)
        (p.nonneg (i+1) (xs := [x]) (by simp [a]))
      exact (show p.term (i+1) [] = 0 by rw [term]).trans_le t
  | cons y ys ih =>
    rw [cons] at h
    rw [List.cons_append]
    induction i with
    | zero =>
      rw [term_zero,term_zero,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (ih 0 h.2) h.1.le
    | succ i t =>
      rw [term_step,term_step,← mul_div_assoc,mul_add,mul_left_comm (x+p.a) (p.step i)]
      exact div_le_div_of_nonneg_right
        (add_le_add (ih _ h.2) (mul_le_mul_of_nonneg_left t (p.sp i).le)) (h.1.den _).le

theorem advance (n : ℕ) (h : p.Good xs) (a : p.Safe x) :
    p.dd n xs ≤ (x+p.a)*p.dd n (xs++[x]) := by
  rw [dd,dd,mul_sum]
  exact sum_le_sum fun i _ => p.shield i h a

structure Major (p : Data) (s t : ℝ) (xs ys : List ℝ) : Prop where
  good : p.Good xs
  good' : p.Good ys
  pos : 0 ≤ t
  terms : ∀ i, s*p.term i xs ≤ t*p.term i ys

variable {p} {s t : ℝ}

theorem Major.sum (h : p.Major s t xs ys) (n : ℕ) : s*p.dd n xs ≤ t*p.dd n ys := by
  rw [dd,dd,mul_sum,mul_sum]
  exact sum_le_sum fun i _ => h.terms i

theorem Major.more (h : p.Major s t xs ys) (a : p.Safe y) (b : y ≤ x) :
    p.Major s t (x::xs) (y::ys) := by
  have g : p.Good (y::ys) := p.cons.mpr ⟨a,h.good'⟩
  refine ⟨p.cons.mpr ⟨a.mono b,h.good⟩,g,h.pos,?_⟩
  intro i
  induction i with
  | zero =>
    rw [term_zero,term_zero,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg h.pos (p.nonneg _ h.good')) (h.terms 0)
      a (add_le_add_left b _)
  | succ i t' =>
    rw [term_step,term_step,← mul_div_assoc,← mul_div_assoc,mul_add,mul_add t,
      mul_left_comm s (p.step i),mul_left_comm t (p.step i)]
    have l := mul_nonneg h.pos (p.nonneg i g)
    exact div_le_div₀
      (add_nonneg (mul_nonneg h.pos (p.nonneg _ h.good')) (mul_nonneg (p.sp i).le l))
      (add_le_add (h.terms _) (mul_le_mul_of_nonneg_left t' (p.sp i).le))
      (a.den _) (add_le_add_left b _)

theorem Major.unit (p : Data) : p.Major 1 1 [] [] :=
  ⟨p.empty,p.empty,zero_le_one,fun _ => le_rfl⟩

end Data

#print axioms Data.advance
#print axioms Data.Major.more
#print axioms Data.Major.sum
end Erdos1020.Slice.Traces.Peak.Nodes
