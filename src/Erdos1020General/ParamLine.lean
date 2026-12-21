import Erdos1020General.ParamProduct

/-! Stable evaluation of the adjacent weights, including the divided difference at small x. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def step (x : ℝ) (r i : ℕ) :=
  let u := (r:ℝ)+i*x
  (i:ℝ) / ((u-1)*(u-r*x))

def quotient (x : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => quotient x r i + (1+x^2*quotient x r i)*step x r i

theorem step_eq (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) :
    (reciprocal m)^2*step (reciprocal m) r i = shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have d : 0 < ((m:ℝ)-1)*r+i := by positivity
  have e : 0 < (m:ℝ)*(r-1)+i := by positivity
  simp only [step,shift,reciprocal]
  rw [show (r:ℝ)+i*(1/(m:ℝ))-1 = (m*(r-1)+i)/(m:ℝ) by field_simp; ring,
    show (r:ℝ)+i*(1/(m:ℝ))-r*(1/(m:ℝ)) = ((m-1)*r+i)/(m:ℝ) by field_simp; ring]
  field_simp

theorem quotient_prod (x : ℝ) (r n : ℕ) :
    1+x^2*quotient x r n = ∏ i ∈ range n, (1+x^2*step x r i) := by
  induction n with
  | zero => simp [quotient]
  | succ n ih =>
    rw [prod_range_succ,← ih,quotient]
    ring

theorem quotient_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure (m+1) r * (1+(reciprocal m)^2*quotient (reciprocal m) r r) = failure m r := by
  rw [quotient_prod]
  simp only [step_eq hm hr]
  rw [← shifted hm hr,mul_div_cancel₀ _ (failure_pos (by omega) hr).ne']

def pack (x y d D p : ℝ) :=
  (weight y d, weight y D, (1-x*y)*x*p / (den y d*den y D))

def targetPair (m r : ℕ) := (lowWeight (m+1) r,lowWeight m r,gap m r)

theorem pack_eq (hm : 2 ≤ m) (hr : 2 ≤ r) {p : ℝ}
    (hp : failure m r-failure (m+1) r = (reciprocal m)^2*p) :
    pack (reciprocal m) (reciprocal r) (failure (m+1) r) (failure m r) p =
      targetPair m r := by
  rw [pack,targetPair,weight_eq hm hr,weight_eq (by omega : 2 ≤ m+1) hr,weighted_gap hm hr,hp]
  congr 2
  rw [reciprocal]
  field_simp

def pairAtX (x : ℝ) (r : ℕ) :=
  let d := varyingRows x r
  let q := quotient x r r
  pack x (reciprocal r) d (d*(1+x^2*q)) (d*q)

def bAtY (y : ℝ) (k : ℕ) := weight y (varyingRank k y)

def pairAtY (y : ℝ) (m : ℕ) :=
  let b := bAtY y (m+1)
  let B := bAtY y m
  (b,B,(B-b)*((m:ℝ)-y))

theorem pairAtX_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    pairAtX (reciprocal m) r = targetPair m r := by
  have e := quotient_eq hm hr
  simp only [pairAtX,fixed_rank (by omega : 1 ≤ m) hr,e]
  apply pack_eq hm hr
  linarith only [e]

theorem bAtY_eq (hk : 2 ≤ k) (hr : 2 ≤ r) : bAtY (reciprocal r) k = lowWeight k r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [bAtY,fixed_marks (by omega) hr,weight_eq hk hr]

theorem pairAtY_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    pairAtY (reciprocal r) m = targetPair m r := by
  simp only [pairAtY,bAtY_eq (by omega : 2 ≤ m+1) hr,bAtY_eq hm hr,targetPair,gap,
    ← inv_rate hm hr,← div_eq_mul_one_div]

#print axioms quotient_eq
#print axioms pack_eq
#print axioms pairAtX_eq
#print axioms pairAtY_eq
end Erdos1020.Slice.Parameters
