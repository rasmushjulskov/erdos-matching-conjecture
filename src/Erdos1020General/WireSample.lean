import Erdos1020General.WireWeights

/-! The polynomial falling factorial is valid even when a requested sample is too small. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

def falling (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (x-j)*falling x j

theorem falling_eq (a j : ℕ) : falling (a:ℝ) j = a.descFactorial j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases h : j ≤ a
    · rw [Nat.cast_sub h]
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : a < j),Nat.cast_zero,mul_zero,
      mul_zero]

theorem falling_pos (hj : j ≤ n) : 0 < falling (n:ℝ) j := by
  rw [falling_eq]
  exact_mod_cast Nat.descFactorial_pos.mpr hj

inductive Pop where
  | all | off | tail
  deriving DecidableEq, Repr

def Pop.size (n m r : ℕ) : Pop → ℕ
  | .all => n
  | .off => n-r
  | .tail => (m+1)*(r-1)

def Pop.count (s : Vars) : Pop → ℝ
  | .all => s.N
  | .off => s.N-s.r
  | .tail => s.N-s.m

def Pop.maxOrder : Pop → ℕ
  | .all => 8
  | .off | .tail => 4

def Pop.prob (s : Vars) (a : Pop) (i j : ℕ) :=
  falling (s.r-i) j / falling (a.count s) j

namespace Space
variable (p : Space n m r)
include p

theorem tail : (m+1)*(r-1) = n-m := by
  have a := p.size
  have b := p.hr
  have e := Nat.mul_le_mul_left (m+1) b
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem check_order (a : Pop) : a.maxOrder ≤ a.size n m r := by
  have h := p.room
  cases a <;> simp only [Pop.maxOrder,Pop.size,p.tail] <;> omega

theorem count_eq (a : Pop) : a.count (source m r) = (a.size n m r:ℝ) := by
  have h := p.room
  cases a with
  | all => exact p.ground.symm
  | off =>
    rw [Pop.count,Pop.size,Nat.cast_sub (by omega : r ≤ n),p.ground]
    rfl
  | tail =>
    rw [Pop.count,Pop.size,p.tail,Nat.cast_sub (by omega : m ≤ n),p.ground]
    rfl

theorem prob_eq (a : Pop) (hi : i ≤ 2) (j : ℕ) :
    inclusionProb (a.size n m r) (r-i) j = a.prob (source m r) i j := by
  have h := p.hr
  rw [inclusionProb,Pop.prob,p.count_eq,falling_eq,
    show (source m r).r - i = ((r-i:ℕ):ℝ) from (Nat.cast_sub (by omega : i ≤ r)).symm,
    falling_eq]

theorem denominator (a : Pop) (hj : j ≤ a.maxOrder) :
    0 < falling (a.count (source m r)) j := by
  rw [p.count_eq]
  exact falling_pos (hj.trans (p.check_order a))

theorem outside (a : Pop) (hi : i ≤ 2) (hj : r-i < j) :
    a.prob (source m r) i j = 0 := by
  rw [← p.prob_eq a hi,inclusionProb,Nat.descFactorial_eq_zero_iff_lt.mpr hj,
    Nat.cast_zero,zero_div]

end Space

theorem small_guard : falling (8:ℝ) 8 = 40320 ∧ falling (8:ℝ) 9 = 0 ∧
    falling (5:ℝ) 4 = 120 ∧ falling (6:ℝ) 4 = 360 ∧ falling (3:ℝ) 8 = 0 := by
  norm_num [falling]

#print axioms falling_eq
#print axioms falling_pos
#print axioms Space.prob_eq
#print axioms Space.denominator
#print axioms Space.outside
#print axioms small_guard
end Erdos1020.Slice.Traces.Moments.Wire
