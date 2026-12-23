import Erdos1020General.OuterJump

/-! Pointwise inequalities for the negative part, with a free positive price on each of the two squared errors. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def negPart (x : ℝ) := max (-x) 0
def posPart (x : ℝ) := max x 0

def badPart (a : Fin n → ℝ) (s : ℝ) (X : Row n) := negPart (lin a X+s)
def goodPart (a : Fin n → ℝ) (s : ℝ) (X : Row n) := posPart (lin a X+s)
def disturbed (a : Fin n → ℝ) (s : ℝ) (Z : Row n → ℝ) (X : Row n) :=
  negPart (lin a X+s+Z X)

theorem half_lip (x y : ℝ) :
    (2*(negPart x-negPart (x+y))-y)^2 ≤ y^2 := by
  unfold negPart
  rcases le_total 0 (-x) with a|a <;> rcases le_total 0 (-(x+y)) with b|b <;>
    simp only [max_eq_left, max_eq_right, a, b] <;> nlinarith

theorem young_price (x y : ℝ) {v : ℝ} (p : 0 < v) :
    x*y/2 ≤ v/4*x^2 + 1/(4*v)*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (v*x-y)]

theorem half_lost (x s z : ℝ) {u : ℝ} (p : 0 < u) :
    -(x*negPart (x+s)) ≤ -(x*negPart (x+s+z)) - 1/2*(x*z) +
      u/4*x^2 + 1/(4*u)*z^2 := by
  have y := young_price (-x) (2*(negPart (x+s)-negPart (x+s+z))-z) p
  linarith only [y,mul_le_mul_of_nonneg_left (half_lip (x+s) z) (by positivity : 0 ≤ 1/(4*u))]

theorem half_jump (x c e : ℝ) :
    -(c*negPart x) ≤ -(c*negPart (x-c-e))+(c+e/2)^2 := by
  have u := half_lip (x-c-e) (c+e)
  rw [show x-c-e+(c+e)=x by ring] at u
  let d := negPart (x-c-e)-negPart x
  change (2*d-(c+e))^2 ≤ _ at u
  change -(c*negPart x) ≤ _
  have t : c*d ≤ (c+e/2)^2 := by
    nlinarith only [u,sq_nonneg (c-(2*d-(c+e)))]
  unfold d at t
  linarith only [t]

theorem half_scalar {b v : ℝ} (p : 0 < v) (lo : 0 ≤ b) (hi : b ≤ 1) (x c e : ℝ)
    (yes : b < 1 → 0 ≤ x) :
    -(c*negPart x)-1/2*(c*e) ≤ -(b*negPart (x-c-e))*c+b*c^2+
      v/4*c^2+(1/(4*v)+1/4)*e^2 := by
  have z : -(c*negPart x) = b*(-(c*negPart x)) := by
    rcases hi.eq_or_lt with h|h
    · rw [h,one_mul]
    rw [negPart,max_eq_right (neg_nonpos.mpr (yes h))]
    ring
  have j := mul_le_mul_of_nonneg_left (half_jump x c e) lo
  have q : ((2*b-1)*e)^2 ≤ e^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [mul_nonneg lo (sub_nonneg.mpr hi)])
  have w := young_price c ((2*b-1)*e) p
  linarith only [z,j,w,mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 1/(4*v)),
    mul_le_mul_of_nonneg_right hi (sq_nonneg e)]

#print axioms half_lip
#print axioms half_lost
#print axioms half_jump
#print axioms half_scalar
end Erdos1020.Slice.Traces.Outer
