import Erdos1020General.ParamPolynomial

/-! Pointwise constants for the corner, simultaneously for both adjacent weights. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

structure Errors where
  l : ℝ
  h : ℝ
  g : ℝ

def Errors.within (e : Errors) (a b c : ℝ) :=
  |e.l| ≤ a ∧ |e.h| ≤ b ∧ |e.g| ≤ c

def corner (direct : Bool) (x y : ℝ) (n t : ℕ) (e : Errors) :=
  let d := Real.exp (L x y n + e.l)
  let h := H x y n + e.h
  let z := x^2*h
  let g := relSeries t z + e.g
  let D := if direct then d*Real.exp z else d*(1+z*g)
  pack x y d D (d*h*g)

theorem restore_log (hm : 24 ≤ m) (hr : 23 ≤ r) :
    Real.exp (logValue m r) = failure (m+1) r :=
  Real.exp_log (failure_pos (by omega) (by omega))

theorem restore_change (hm : 24 ≤ m) (hr : 23 ≤ r) :
    failure (m+1) r * Real.exp (change m r) = failure m r := by
  have p := rec_pos (by omega : 1 ≤ m)
  have f := restore_log hm hr
  rw [← f,← Real.exp_add,change,deltaLog,mul_div_cancel₀ _ (by positivity),add_sub_cancel,
      Real.exp_log (failure_pos (by omega) (by omega))]

theorem corner_pair (hm : 24 ≤ m) (hr : 23 ≤ r) (n t : ℕ) :
    ∃ e : Errors, e.within (tailL n) (tailH n) (tailG t) ∧
      ∀ direct, corner direct (reciprocal m) (reciprocal r) n t e = targetPair m r := by
  let a := logValue m r - logPart (reciprocal m) r n
  let b := deltaLog m r - diffPart (reciprocal m) r n
  obtain ⟨g,c,d⟩ := rel_residual (change_small hm hr).le t
  refine ⟨⟨a,b,g-relSeries t (change m r)⟩,⟨log_tail hm hr n,diff_tail hm hr n,c⟩,?_⟩
  have f := restore_change hm hr
  have u : failure (m+1) r * (1+change m r*g) = failure m r := by rw [← d,f]
  have z : failure m r - failure (m+1) r =
      (reciprocal m)^2*(failure (m+1) r*deltaLog m r*g) := by
    unfold change at u
    linarith only [u]
  have l : L (reciprocal m) (reciprocal r) n + a = logValue m r := by
    rw [L_eq (by omega)]; unfold a; ring
  have h : H (reciprocal m) (reciprocal r) n + b = deltaLog m r := by
    rw [H_eq (by omega)]; unfold b; ring
  have v : relSeries t (change m r) + (g-relSeries t (change m r)) = g := by ring
  have s : (reciprocal m)^2 * deltaLog m r = change m r := rfl
  intro direct
  cases direct <;> simp only [corner,l,h,restore_log hm hr,s,v,ite_true,Bool.false_eq_true,
    ite_false,f,u] <;> exact pack_eq (by omega) (by omega) z

def prec : ℝ := 1/2^90

theorem corner_25 (hm : 24 ≤ m) (hr : 23 ≤ r) :
    ∃ e : Errors, e.within prec prec prec ∧
      corner true (reciprocal m) (reciprocal r) 25 15 e = targetPair m r := by
  obtain ⟨e,⟨a,b,c⟩,h⟩ := corner_pair hm hr 25 15
  exact ⟨e,⟨a.trans tail_25.1.le,b.trans tail_25.2.le,c.trans tail_15.le⟩,h true⟩

theorem corner_36 (hm : 24 ≤ m) (hr : 23 ≤ r) :
    ∃ e : Errors, e.within (tailL 36) (tailH 36) (tailG 24) ∧
      corner false (reciprocal m) (reciprocal r) 36 24 e = targetPair m r := by
  obtain ⟨e,h,p⟩ := corner_pair hm hr 36 24
  exact ⟨e,h,p false⟩

#print axioms restore_log
#print axioms restore_change
#print axioms corner_pair
#print axioms corner_25
#print axioms corner_36
end Erdos1020.Slice.Parameters
