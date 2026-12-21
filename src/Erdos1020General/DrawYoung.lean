import Mathlib.Analysis.Real.Sqrt
import Erdos1020General.DrawRecurrence

/-! From two marginal power bounds to an arbitrary product of local powers. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s r d : ℕ} {S : Row n} {c : Fin n → ℝ}

variable {x y : ℝ} {a b : ℕ}

theorem tangent (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℕ) :
    ((a:ℝ)+1)*y^a*(x-y) ≤ x^(a+1)-y^(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ]
    have h := mul_nonneg (show (0:ℝ) ≤ ((a:ℝ)+1)*y^a by positivity) (sq_nonneg (x-y))
    simp only [pow_succ] at *
    linarith only [mul_le_mul_of_nonneg_left ih hx, h]

theorem weighted (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℕ) :
    ((a:ℝ)+b) * (x^a*y^b) ≤ (a:ℝ)*x^(a+b) + (b:ℝ)*y^(a+b) := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      have u := mul_le_mul_of_nonneg_left (tangent hx hy b)
        (show 0 ≤ ((a:ℝ)+1)*x^(a+1) by positivity)
      have v := mul_le_mul_of_nonneg_left (tangent hy hx a)
        (show 0 ≤ ((b:ℝ)+1)*y^(b+1) by positivity)
      have w := mul_nonneg (show 0 ≤ ((a:ℝ)+1)*((b:ℝ)+1)*x^a*y^b by positivity) (sq_nonneg (x-y))
      rw [pow_add x (a+1) (b+1),pow_add y (a+1) (b+1),Nat.cast_succ,Nat.cast_succ]
      simp only [pow_succ] at *
      linarith only [u,v,w]

def size (c : Fin n → ℝ) (X : Row n) := Real.sqrt (power c 2 X)
theorem size_nn (c : Fin n → ℝ) (X : Row n) : 0 ≤ size c X := Real.sqrt_nonneg _
theorem size_sq (c : Fin n → ℝ) (X : Row n) :
    size c X ^ 2 = power c 2 X := Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))

theorem local_power (c : Fin n → ℝ) (X : Row n) (hd : 2 ≤ d) :
    |power c d X| ≤ size c X ^ d := by
  have t (i) (hi : i ∈ X) : |c i| ≤ size c X := by
    have le : |c i|^2 ≤ size c X ^ 2 := by
      rw [sq_abs,size_sq]
      exact single_le_sum (f := fun j => c j^2) (fun j _ => sq_nonneg _) hi
    exact le_of_sq_le_sq le (size_nn _ _)
  have e : (∑ i ∈ X, c i^2 * size c X ^ (d-2)) = size c X ^ d := by
    rw [← sum_mul,← show size c X ^ 2 = ∑ i ∈ X, c i^2 from size_sq _ _,
      ← pow_add,Nat.add_sub_of_le hd]
  rw [← e]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => point_power (t i hi) hd)

open Sampling

theorem split_local (p : List ℕ) (hp : ∀ j ∈ p, 1 ≤ j) :
    ∃ a b : ℕ, a+b = p.sum ∧ ∀ (c : Fin n → ℝ) (X : Row n),
        |monomial c p X| ≤ |lin c X|^a * size c X ^ b := by
  induction p with
  | nil => exact ⟨0,0,rfl,fun _ _ => by simp [monomial]⟩
  | cons j p ih =>
    obtain ⟨a,b,e,h⟩ := ih (fun i hi => hp _ (List.mem_cons_of_mem _ hi))
    have hj := hp _ (List.mem_cons_self (a := j) (l := p))
    have f (c : Fin n → ℝ) (X : Row n) :
        |monomial c (j::p) X| = |power c j X| * |monomial c p X| := by
      simp only [monomial,List.map_cons,List.prod_cons,abs_mul]
    rcases hj.eq_or_lt with ht | ht
    · subst j
      refine ⟨a+1,b,by simp only [List.sum_cons]; omega,fun c X => ?_⟩
      rw [f,pow_succ',mul_assoc,show power c 1 X = lin c X by simp [power,lin]]
      exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)
    refine ⟨a,j+b,by simp only [List.sum_cons]; omega,fun c X => ?_⟩
    rw [f,pow_add,mul_left_comm _ (size c X ^ j)]
    exact mul_le_mul (local_power c X ht) (h _ _) (abs_nonneg _) (pow_nonneg (size_nn _ _) _)

#print axioms tangent
#print axioms weighted
#print axioms local_power
#print axioms split_local
end Erdos1020.Slice.Traces.Draw
