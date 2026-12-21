import Erdos1020General.ParamLine

/-! The telescoping update for the other line checker and the point formula. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def left (x y : ℝ) (i : ℕ) := 1 - y/(1+x*y*i)
def right (x y : ℝ) (i : ℕ) := 1 - y*(1-x)/(1-x+x*y*i)
def offset (x y : ℝ) (i : ℕ) :=
  y*y*i / ((1+x*y*i)*(1-x+x*y*i))

def crossed (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => crossed x y j * right x y j + (∏ i ∈ range j, left x y i) * offset x y j

theorem single (hx : 0 ≤ x) (tx : x < 1) (hy : 0 ≤ y) (i : ℕ) :
    right x y i - left x y i = x^2*offset x y i := by
  have a : 0 < 1-x := by linarith
  rw [right,left,offset]
  field_simp
  ring

theorem cross_eq (hx : 0 ≤ x) (tx : x < 1) (hy : 0 ≤ y) (j : ℕ) :
    (∏ i ∈ range j, right x y i) - (∏ i ∈ range j, left x y i) = x^2*crossed x y j := by
  induction j with
  | zero => simp [crossed]
  | succ j ih =>
    rw [prod_range_succ,prod_range_succ,crossed]
    linear_combination right x y j * ih + (∏ i ∈ range j, left x y i) * single hx tx hy j

theorem left_eq (hr : 2 ≤ r) (x : ℝ) :
    (∏ i ∈ range r, left x (reciprocal r) i) = varyingRows x r := by
  refine prod_congr rfl fun i _ => ?_
  rw [left,reciprocal,
    show 1+x*(1/(r:ℝ))*i = (r+i*x)/(r:ℝ) by field_simp,
    div_div_div_comm,div_self (by positivity : (r:ℝ) ≠ 0),div_one]

theorem right_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (∏ i ∈ range r, right (reciprocal m) (reciprocal r) i) = failure m r := by
  have a := fixed_rank (by omega : 1 ≤ m-1) hr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m),rec_prev hm,← left_eq hr] at a
  rw [← a]
  refine prod_congr rfl fun i _ => ?_
  have h := sub_pos.mpr (rec_lt hm)
  rw [right,left,div_mul_eq_mul_div,div_mul_eq_mul_div,
    show (1:ℝ)+reciprocal m*reciprocal r*i/(1-reciprocal m) =
      (1-reciprocal m+reciprocal m*reciprocal r*i)/(1-reciprocal m)
        by rw [add_div,div_self h.ne'],div_div_eq_mul_div]

def telescoped (x y : ℝ) (r : ℕ) :=
  pack x y (∏ i ∈ range r, left x y i) (∏ i ∈ range r, right x y i) (crossed x y r)

theorem telescoped_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    telescoped (reciprocal m) (reciprocal r) r = targetPair m r := by
  have hx := rec_pos (by omega : 1 ≤ m)
  have hy := rec_pos (by omega : 1 ≤ r)
  have e := cross_eq hx.le (rec_lt hm) hy.le r
  rw [right_eq hm hr,left_eq hr,fixed_rank (by omega) hr] at e
  rw [telescoped,left_eq hr,fixed_rank (by omega) hr,right_eq hm hr]
  exact pack_eq hm hr e

def smallerChoice (n a b : ℕ) :=
  (((n-max a b).choose (min a b) : ℕ):ℝ)/n.choose (min a b)

theorem smallerChoice_eq (room : m+r ≤ n) :
    smallerChoice n m r = (((n-m).choose r : ℕ):ℝ)/n.choose r := by
  unfold smallerChoice
  rcases Nat.le_total r m with h|h
  · rw [max_eq_left h,min_eq_right h]
  rw [max_eq_right h,min_eq_left h]
  simpa only [inv_div] using congrArg Inv.inv (exchange room).symm

theorem point_weight (hm : 1 ≤ m) (hr : 2 ≤ r) :
    weight (reciprocal r) (smallerChoice ((m+1)*r-1) m r) = lowWeight (m+1) r := by
  have room : m+r ≤ (m+1)*r-1 := by
    have := Nat.mul_le_mul_left m hr
    rw [Nat.succ_mul]
    omega
  rw [smallerChoice_eq room]
  exact weight_eq (by omega) hr

#print axioms cross_eq
#print axioms telescoped_eq
#print axioms point_weight
end Erdos1020.Slice.Parameters
