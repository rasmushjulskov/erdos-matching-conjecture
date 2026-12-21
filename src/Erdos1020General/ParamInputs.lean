import Erdos1020General.ParamCorner

/-! All seven parameter inputs in each of the four domain types. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

structure Inputs where
  x : ℝ
  y : ℝ
  b : ℝ
  B : ℝ
  change : ℝ
  bt : ℝ
  Bt : ℝ

def exactInputs (m r : ℕ) : Inputs :=
  ⟨reciprocal m,reciprocal r,lowWeight (m+1) r,lowWeight m r,gap m r,
    lowWeight (m+1) (r-1),lowWeight m (r-1)⟩

def join (x y : ℝ) (high low : ℝ × ℝ × ℝ) : Inputs :=
  ⟨x,y,high.1,high.2.1,high.2.2,low.1,low.2.1⟩

def point (k r : ℕ) :=
  weight (reciprocal r) (smallerChoice (k*r-1) (k-1) r)

theorem point_eq (hk : 2 ≤ k) (hr : 2 ≤ r) : point k r = lowWeight k r := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact point_weight (by omega) hr

def fixed (m r : ℕ) : Inputs :=
  let b := point (m+1) r
  let B := point m r
  ⟨reciprocal m,reciprocal r,b,B,(B-b)*((m:ℝ)-reciprocal r),point (m+1) (r-1),point m (r-1)⟩

def lineX (x : ℝ) (r : ℕ) :=
  join x (reciprocal r) (pairAtX x r) (pairAtX x (r-1))

def lineY (y : ℝ) (m : ℕ) :=
  join (reciprocal m) y (pairAtY y m) (pairAtY (y/(1-y)) m)

def rectangle (direct : Bool) (x y : ℝ) (n t : ℕ) (u v : Errors) :=
  join x y (corner direct x y n t u) (corner direct x (y/(1-y)) n t v)

theorem fixed_eq (hm : 2 ≤ m) (hr : 3 ≤ r) : fixed m r = exactInputs m r := by
  have t := (show 2 ≤ r-1 by omega)
  have s := (show 2 ≤ r by omega)
  have k := (show 2 ≤ m+1 by omega)
  simp only [fixed,point_eq hm t,point_eq hm s,point_eq k t,point_eq k s,exactInputs,
    gap,← inv_rate hm s,← div_eq_mul_one_div]

theorem lineX_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    lineX (reciprocal m) r = exactInputs m r := by
  rw [lineX,pairAtX_eq hm (by omega),pairAtX_eq hm (by omega)]
  rfl

theorem lineY_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    lineY (reciprocal r) m = exactInputs m r := by
  rw [lineY,← rec_prev (by omega),pairAtY_eq hm (by omega),pairAtY_eq hm (by omega)]
  rfl

theorem rectangle_direct (hm : 24 ≤ m) (hr : 24 ≤ r) :
    ∃ u v : Errors, u.within prec prec prec ∧ v.within prec prec prec ∧
      rectangle true (reciprocal m) (reciprocal r) 25 15 u v = exactInputs m r := by
  obtain ⟨u,hu,eu⟩ := corner_25 hm (by omega : 23 ≤ r)
  obtain ⟨v,hv,ev⟩ := corner_25 hm (by omega : 23 ≤ r-1)
  refine ⟨u,v,hu,hv,?_⟩
  rw [rectangle,← rec_prev (by omega),eu,ev]
  rfl

theorem rectangle_integer (hm : 24 ≤ m) (hr : 24 ≤ r) :
    ∃ u v : Errors, u.within (tailL 36) (tailH 36) (tailG 24) ∧
      v.within (tailL 36) (tailH 36) (tailG 24) ∧
      rectangle false (reciprocal m) (reciprocal r) 36 24 u v = exactInputs m r := by
  obtain ⟨u,hu,eu⟩ := corner_36 hm (by omega : 23 ≤ r)
  obtain ⟨v,hv,ev⟩ := corner_36 hm (by omega : 23 ≤ r-1)
  refine ⟨u,v,hu,hv,?_⟩
  rw [rectangle,← rec_prev (by omega),eu,ev]
  rfl

#print axioms fixed_eq
#print axioms lineX_eq
#print axioms lineY_eq
#print axioms rectangle_direct
#print axioms rectangle_integer
end Erdos1020.Slice.Parameters
