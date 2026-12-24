import Erdos1020General.PeakStep
import Erdos1020General.SectionRates

/-! Uniform contraction above the first projection on the free layers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments Ordered.Sections
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {P t j : ℕ} {x : ℝ}

structure Steps (P r t : ℕ) (x : ℝ) : Prop where
  room : 2*r ≤ P
  ranks : 1 ≤ t ∧ t ≤ r
  floor : 1/(P:ℝ) ≤ x
  cap : x ≤ 1/2
  step : ∀ i : ℕ, 1 ≤ i → Slice.factor P r t (i+1) ≤ x^2 * Slice.factor P r t i

theorem ratio_decay {q : ℕ} (hm : 2 ≤ m) (h : m*(t-1) ≤ q-1) (hj : 1 ≤ j) :
    ((t-j:ℕ):ℝ) / (q-j:ℕ) ≤ 1/(m:ℝ) := by
  by_cases a : j ≤ t
  · have u : m * (t-j)+m*(j-1) = m*(t-1) := by
      rw [← Nat.mul_add,show t-j+(j-1) = t-1 by omega]
    have w := Nat.mul_le_mul_right (j-1) hm
    simpa [lo] using Ordered.Sections.lo_x (t := t-j+1) (q := q-j+1) hm (by simp; omega)
  rw [Nat.sub_eq_zero_of_le (by omega : t ≤ j),Nat.cast_zero,zero_div]
  positivity

theorem steps (a : Fin n) (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    Steps (ground a).card r (r-1) (1/(m:ℝ)) := by
  have P : (ground a).card = n-1 := by simp [ground]
  have z := Nat.mul_le_mul_right r hm
  have k := Nat.mul_le_mul_left m hr
  have q : n = m*r+r-1 := by rw [pop, Nat.add_mul, one_mul]
  have m1 : m*(r-1) = m*r-m := by rw [Nat.mul_sub,Nat.mul_one]
  have m2 : m*(r-1-1) = m*r-m-m := by rw [Nat.mul_sub,Nat.mul_one,m1]
  refine ⟨by omega,⟨by omega,by omega⟩,
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast
      (by omega : m ≤ (ground a).card)),
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm),?_⟩
  intro i hi
  rw [Slice.factor,ratio_step,ratio_step,mul_mul_mul_comm,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (ratio_decay hm (by omega) hi) (ratio_decay hm (by omega) hi)
    (by positivity) (by positivity)) (mul_nonneg (ratio_nonneg ..) (ratio_nonneg ..))

theorem factor_nn (P r t j : ℕ) : 0 ≤ Slice.factor P r t j :=
  mul_nonneg (ratio_nonneg ..) (ratio_nonneg ..)

theorem Steps.nonneg (s : Steps P r t x) : 0 ≤ x := le_trans (by positivity) s.floor

theorem Steps.quarter (s : Steps P r t x) (hj : 1 ≤ j) :
    Slice.factor P r t (j+1) ≤ 1/4 * Slice.factor P r t j := by
  apply (s.step j hj).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith [s.nonneg,s.cap]) (factor_nn ..)

theorem Steps.energy (s : Steps P r t x) (hj : 2 ≤ j) :
    level P j * Slice.factor P r t j ≤ 2 * Slice.factor P r t 2 := by
  have p := s.room
  have a := s.ranks
  have hp : (0:ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have lj : level P j ≤ (j:ℝ) := by
    have d : (2:ℝ) ≤ j := by exact_mod_cast hj
    rw [level, div_le_iff₀ hp]
    nlinarith
  refine (mul_le_mul_of_nonneg_right lj (factor_nn ..)).trans ?_
  clear lj
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have e : (2:ℝ) ≤ j := by exact_mod_cast h
    apply le_trans (mul_le_mul_of_nonneg_left (s.quarter (by omega : 1 ≤ j)) (by positivity))
    rw [← mul_assoc,Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right (by linarith : ((j:ℝ)+1)*(1/4) ≤ j) (factor_nn ..)).trans ih

#print axioms steps
#print axioms Steps.energy
end Erdos1020.Slice.Traces.Peak
