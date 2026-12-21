import Erdos1020General.ParamRelative

/-! Evaluate the finite polynomials without the rank or a sum over labels. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def faul (y : ℝ) (j : ℕ) : ℝ :=
  (1-∑ a ∈ range j, if _h : a < j then
    (j+1).choose a * y^(j-a)*faul y a else 0) / ((j:ℝ)+1)
termination_by j

theorem faul_eq (y : ℝ) (j : ℕ) :
    faul y j =
      (1-∑ a ∈ range j, (j+1).choose a * y^(j-a)*faul y a) / ((j:ℝ)+1) := by
  rw [faul]
  congr 2
  exact sum_congr rfl fun a ha => dite_eq_left (mem_range.mp ha)

theorem faul_mean (hr : 1 ≤ r) (j : ℕ) :
    faul (reciprocal r) j = powerMean r j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [faul_eq,power_step hr]
    congr 2
    exact sum_congr rfl fun a ha => by rw [ih a (mem_range.mp ha)]

def coeff (y : ℝ) (j : ℕ) :=
  (-1:ℝ)^(j+1+1) * faul y (j+1) * geo y (j+1) / ((j:ℝ)+1)

def horner (x : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => a k + x*horner x a (k+1) i

theorem horner_sum (x : ℝ) (a : ℕ → ℝ) (k n : ℕ) :
    horner x a k n = ∑ j ∈ range n, x^j * a (k+j) := by
  induction n generalizing k with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,sum_range_succ',pow_zero,one_mul,Nat.add_zero,add_comm (a _),
      mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ',← mul_assoc,show k+1+j = k+(j+1) by omega]

def L (x y : ℝ) (n : ℕ) :=
  -(∑ j ∈ range (n+1), y^j/((j:ℝ)+1)) + x*horner x (coeff y) 0 n

def H (x y : ℝ) (n : ℕ) :=
  horner x (fun j => coeff y j*geo x (j+1)) 0 n

theorem L_eq (hr : 1 ≤ r) (x : ℝ) (n : ℕ) :
    L x (reciprocal r) n = logPart x r n := by
  simp only [L,logPart,horner_sum,Nat.zero_add,coeff,faul_mean hr,wave,mul_sum,pow_succ',
    mul_assoc]

theorem H_eq (hr : 1 ≤ r) (x : ℝ) (n : ℕ) :
    H x (reciprocal r) n = diffPart x r n := by
  simp only [H,diffPart,horner_sum,Nat.zero_add,coeff,faul_mean hr,wave,mul_assoc]

#print axioms faul_eq
#print axioms faul_mean
#print axioms horner_sum
#print axioms L_eq
#print axioms H_eq
end Erdos1020.Slice.Parameters
