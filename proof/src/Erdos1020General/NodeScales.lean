import Erdos1020General.NodeMajor

/-! Monotonicity after cancelling one or two initial denominators, including paths with no horizontal move. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

theorem atom_zero (h : p.Safe x) : (x+p.a)*p.term 0 [x] = 1 := by
  rw [p.first h,term]
theorem atom_succ (i : ℕ) (x : ℝ) :
    p.term (i+1) [x] = p.step i*p.term i [x]/(x+p.base (i+1)) := by
  rw [term_step,show p.term (i+1) [] = 0 by rw [term],zero_add]

theorem single (a : p.Safe y) (b : y ≤ x) :
    p.Major (x+p.a) (y+p.a) [x] [y] := by
  have g : p.Good [y] := by simp [a]
  refine ⟨by simp [a.mono b],g,a.le,?_⟩
  intro i
  induction i with
  | zero => rw [p.atom_zero (a.mono b),p.atom_zero a]
  | succ i e =>
    rw [atom_succ,atom_succ,← mul_div_assoc,← mul_div_assoc,
      mul_left_comm (x+p.a) (p.step i),mul_left_comm (y+p.a) (p.step i)]
    exact div_le_div₀ (mul_nonneg (p.sp i).le (mul_nonneg a.le (p.nonneg i g)))
      (mul_le_mul_of_nonneg_left e (p.sp i).le) (a.den _) (add_le_add_left b _)

def scale (x : ℝ) := (x+p.a)*(x+p.base 1)
theorem scale_pos (a : p.Safe y) : 0 < p.scale y := mul_pos a (a.den _)

theorem twice_step (a : p.Safe y) (b : y ≤ x) (i : ℕ) :
    p.scale x*p.term (i+1) [x] ≤ p.scale y*p.term (i+1) [y] := by
  induction i with
  | zero =>
    have t : ∀ u : ℝ, p.Safe u → p.scale u*p.term 1 [u] = p.step 0 := by
      intro u h
      rw [scale,mul_assoc,p.rec_step 0 h,show p.term 1 [] = 0 by rw [term],
        zero_add,mul_left_comm,p.atom_zero h,mul_one]
    rw [t x (a.mono b),t y a]
  | succ i e =>
    rw [p.atom_succ (i+1) x,p.atom_succ (i+1) y,← mul_div_assoc,← mul_div_assoc,
      mul_left_comm (p.scale x) (p.step _),mul_left_comm (p.scale y) (p.step _)]
    exact div_le_div₀ (mul_nonneg (p.sp _).le (mul_nonneg (p.scale_pos a).le
      (p.nonneg _ (by simp [a])))) (mul_le_mul_of_nonneg_left e (p.sp _).le)
      (a.den _) (add_le_add_left b _)

theorem twice (a : p.Safe y) (b : y ≤ x) :
    p.Major (p.scale x) (p.scale y) [x+p.B,x] [y+p.B,y] := by
  have d : 0 ≤ p.B := p.bp.le
  have f : p.Safe (y+p.B) := a.mono (le_add_of_nonneg_right d)
  have g : p.Good [y+p.B,y] := by simp [a,f]
  have e := add_le_add_left b p.B
  refine ⟨by simp [a.mono b,f.mono e],g,(p.scale_pos a).le,?_⟩
  intro i
  induction i with
  | zero =>
    have t : ∀ u : ℝ, p.Safe u → p.scale u*p.term 0 [u+p.B,u] = 1 := by
      intro u h
      have l : p.Safe (u+p.B) := h.mono (le_add_of_nonneg_right d)
      have k : u+p.base 1 = u+p.B+p.a := by rw [base,Nat.cast_one]; ring
      rw [scale,k,mul_assoc,p.first l,p.atom_zero h]
    rw [t x (a.mono b),t y a]
  | succ i t =>
    rw [p.term_step i (x+p.B),p.term_step i (y+p.B),← mul_div_assoc,← mul_div_assoc,mul_add,mul_add (p.scale y),
      mul_left_comm (p.scale x) (p.step i),mul_left_comm (p.scale y) (p.step i)]
    have y₀ := (p.scale_pos a).le
    exact div_le_div₀ (add_nonneg (mul_nonneg y₀ (p.nonneg _ (by simp [a])))
      (mul_nonneg (p.sp i).le (mul_nonneg y₀ (p.nonneg _ g))))
      (add_le_add (p.twice_step a b i) (mul_le_mul_of_nonneg_left t (p.sp i).le))
      (f.den _) (add_le_add_left e _)

end Data

#print axioms Data.single
#print axioms Data.twice_step
#print axioms Data.twice
end Erdos1020.Slice.Traces.Peak.Nodes
