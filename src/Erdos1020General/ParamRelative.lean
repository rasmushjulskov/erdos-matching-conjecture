import Erdos1020General.ParamExp

/-! The exponential difference divided by its argument, including a zero argument. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def relSeries (n : ℕ) (x : ℝ) := ∑ i ∈ range n, x^i/((i+1).factorial:ℝ)
def tailG (n : ℕ) := (1/200:ℝ)^n/(1-1/200)

theorem rel_eq (n : ℕ) (x : ℝ) : expSeries (n+1) x = 1+x*relSeries n x := by
  rw [expSeries,sum_range_succ',relSeries,mul_sum,add_comm]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem rel_tail (h : |x| ≤ 1/200) (n : ℕ) :
    |Real.exp x-(1+x*relSeries n x)| ≤ |x| * tailG n := by
  have a : |x|/((n+1).succ:ℝ) ≤ 1/200 :=
    (div_le_self (abs_nonneg x) (by rw [Nat.cast_succ]; simp; positivity)).trans h
  rw [← rel_eq]
  refine (exp_tail (by norm_num) (by norm_num) a).trans ?_
  rw [tailG,← mul_div_assoc,term]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have f : (1:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_pos (n+1)
  refine (div_le_self (by positivity) f).trans ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) h n) (abs_nonneg x)

theorem rel_residual (h : |x| ≤ 1/200) (n : ℕ) :
    ∃ g : ℝ, |g-relSeries n x| ≤ tailG n ∧ Real.exp x = 1+x*g := by
  by_cases z : x = 0
  · refine ⟨relSeries n x,?_,by simp [z]⟩
    rw [sub_self,abs_zero]
    unfold tailG
    exact div_nonneg (by positivity) (by norm_num)
  let g := (Real.exp x-1)/x
  have e : Real.exp x = 1+x*g := by unfold g; field_simp; ring
  refine ⟨g,?_,e⟩
  have a := rel_tail h n
  rw [e,add_sub_add_left_eq_sub,← mul_sub,abs_mul] at a
  exact le_of_mul_le_mul_left a (abs_pos.mpr z)

theorem tail_15 : tailG 15 < 1/2^90 := by norm_num [tailG]

def nest (x : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1+x*nest x (i+1) n/((i:ℝ)+1)

theorem nest_sum (x : ℝ) (i n : ℕ) :
    nest x i n/(i.factorial:ℝ) =
      ∑ j ∈ range (n+1), x^j/((i+j).factorial:ℝ) := by
  induction n generalizing i with
  | zero => simp [nest]
  | succ n ih =>
    rw [nest,sum_range_succ',add_comm (∑ _j ∈ _, _),pow_zero,Nat.add_zero,add_div]
    congr 1
    have e : x * (nest x (i+1) n / ((i+1).factorial:ℝ)) =
        x * nest x (i+1) n / ((i:ℝ)+1) / (i.factorial:ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← mul_div_assoc,div_div]
    rw [← e,ih,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show i+1+j = i+(j+1) by omega,pow_succ']
    ring

theorem nest_exp (x : ℝ) (n : ℕ) : nest x 0 n = expSeries (n+1) x := by
  simpa only [expSeries,Nat.zero_add,Nat.factorial_zero,Nat.cast_one,div_one] using nest_sum x 0 n

theorem nest_rel (x : ℝ) (n : ℕ) : nest x 1 n = relSeries (n+1) x := by
  simpa only [relSeries,Nat.add_comm 1,Nat.factorial_one,Nat.cast_one,div_one] using nest_sum x 1 n

#print axioms rel_eq
#print axioms rel_tail
#print axioms rel_residual
#print axioms tail_15
#print axioms nest_sum
#print axioms nest_exp
#print axioms nest_rel
end Erdos1020.Slice.Parameters
