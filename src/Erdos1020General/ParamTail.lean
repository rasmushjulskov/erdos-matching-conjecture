import Erdos1020General.ParamMajorant

/-! Explicit rational remainders for both truncation orders. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def tailL (n : ℕ) := 2*q^(n+1)/(1-q)
def tailH (n : ℕ) := 24*q^(n+1)*(((n:ℝ)+1)/(1-q) + q/(1-q)^2)

theorem telescope_bound (f g : ℕ → ℝ) (l : ℝ) (h : Tendsto f atTop (𝓝 l))
    (p : ∀ i, 0 ≤ g i) (e : ∀ i, |f (i+1)-f i| ≤ g i-g (i+1)) (n : ℕ) :
    |l-f n| ≤ g n := by
  have t (j : ℕ) (hj : n ≤ j) : |f j-f n| ≤ g n-g j := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      refine (abs_sub_le (f (j+1)) (f j) (f n)).trans ?_
      linarith only [ih,e j]
  refine le_of_tendsto ((h.sub_const (f n)).abs) (eventually_atTop.2 ⟨n,fun j hj => ?_⟩)
  exact (t j hj).trans (sub_le_self _ (p j))

theorem log_tail (hm : 24 ≤ m) (hr : 23 ≤ r) (n : ℕ) :
    |logValue m r-logPart (reciprocal m) r n| ≤ tailL n := by
  have x := rec_pos (by omega : 1 ≤ m)
  refine telescope_bound _ _ _ (limit_L (by omega : 23 ≤ m) hr)
    (fun j => by norm_num [tailL,q]; positivity) (fun i => ?_) n
  refine (step_L hr x.le (low_x hm) i).trans (le_of_eq ?_)
  rw [tailL,tailL,pow_succ _ (i+1)]
  unfold q
  ring

theorem diff_tail (hm : 24 ≤ m) (hr : 23 ≤ r) (n : ℕ) :
    |deltaLog m r-diffPart (reciprocal m) r n| ≤ tailH n := by
  have x := rec_pos (by omega : 1 ≤ m)
  refine telescope_bound _ _ _ (limit_H hm hr)
    (fun j => by norm_num [tailH,q]; positivity) (fun i => ?_) n
  refine (step_H hr x.le (low_x hm) i).trans (le_of_eq ?_)
  rw [tailH,tailH,pow_succ _ (i+1),Nat.cast_succ]
  unfold q
  ring

def change (m r : ℕ) := (reciprocal m)^2*deltaLog m r

theorem diff_small (hm : 24 ≤ m) (hr : 23 ≤ r) : |deltaLog m r| < 2 := by
  have a := diff_tail hm hr 0
  rw [show diffPart (reciprocal m) r 0 = 0 by simp [diffPart],sub_zero] at a
  exact lt_of_le_of_lt a (by norm_num [tailH,q])

theorem change_small (hm : 24 ≤ m) (hr : 23 ≤ r) : |change m r| < 1/200 := by
  have x := rec_pos (by omega : 1 ≤ m)
  rw [change,abs_mul,abs_pow,abs_of_pos x]
  exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ x.le (low_x hm) 2)
    (diff_small hm hr).le (abs_nonneg _) (by positivity)) (by norm_num)

theorem tail_25 : tailL 25 < 1/2^90 ∧ tailH 25 < 1/2^90 := by
  norm_num [tailL,tailH,q]

#print axioms telescope_bound
#print axioms log_tail
#print axioms diff_tail
#print axioms diff_small
#print axioms change_small
#print axioms tail_25
end Erdos1020.Slice.Parameters
