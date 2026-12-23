import Erdos1020General.PeakBid

/-! Use an affine tangent for the square root and check a concave quadratic at both endpoints. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

structure Ends (b : View ℝ) (a : Bid ℝ) : Prop where
  p : 0 < a.t₀
  q : 0 < a.t₁
  left : a.G*(0)*(1+a.t₀)+(a.r)^2*(1+1/a.t₀) < (a.H-(0))*(a.m₀+a.m₁*(0))
  left_mid : a.G*((b.S-a.s)/3)*(1+a.t₀)+(a.r)^2*(1+1/a.t₀) < (a.H-((b.S-a.s)/3))*(a.m₀+a.m₁*((b.S-a.s)/3))
  right_mid : a.G*((b.S-a.s)/3)*(1+a.t₁)+(a.r)^2*(1+1/a.t₁) < (a.H-((b.S-a.s)/3))*(a.m₀+a.m₁*((b.S-a.s)/3))
  right : a.G*(b.S-a.s)*(1+a.t₁)+(a.r)^2*(1+1/a.t₁) < (a.H-(b.S-a.s))*(a.m₀+a.m₁*(b.S-a.s))

open scoped Arithmetic in
def checkEnds (b : View Wire) (a : Bid Wire) : Check :=
  (0 <ₒ a.t₀) &&ₒ
  (0 <ₒ a.t₁) &&ₒ
  (a.G*(0)*(1+a.t₀)+sqr (a.r)*(1+1/a.t₀) <ₒ (a.H-(0))*(a.m₀+a.m₁*(0))) &&ₒ
  (a.G*((b.S-a.s)/3)*(1+a.t₀)+sqr (a.r)*(1+1/a.t₀) <ₒ (a.H-((b.S-a.s)/3))*(a.m₀+a.m₁*((b.S-a.s)/3))) &&ₒ
  (a.G*((b.S-a.s)/3)*(1+a.t₁)+sqr (a.r)*(1+1/a.t₁) <ₒ (a.H-((b.S-a.s)/3))*(a.m₀+a.m₁*((b.S-a.s)/3))) &&ₒ
  (a.G*(b.S-a.s)*(1+a.t₁)+sqr (a.r)*(1+1/a.t₁) <ₒ (a.H-(b.S-a.s))*(a.m₀+a.m₁*(b.S-a.s)))

set_option maxHeartbeats 1500000 in
theorem Ends.sound (b : View Wire) (a : Bid Wire) (input : (checkEnds b a).claim) :
    Ends b.read a.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := input
  exact ⟨h0,h1,h2,h3,h4,h5⟩

private theorem tangent {m k H G r l h y t : ℝ} (p : 0 < t) (u : 0 ≤ k)
    (gy : 0 ≤ G*y) (hl : l < h) (a : l ≤ y) (b : y ≤ h)
    (low : G*l*(1+t)+r^2*(1+1/t) < (H-l)*(m+k*l))
    (high : G*h*(1+t)+r^2*(1+1/t) < (H-h)*(m+k*h)) :
    G*y+2*r*Real.sqrt (G*y)+r^2 < (H-y)*(m+k*y) := by
  have z : 2*r*Real.sqrt (G*y) ≤ G*y*t+r^2*(1/t) := by
    rw [← div_eq_mul_one_div,← sub_le_iff_le_add',le_div_iff₀ p]
    have w := sq_nonneg (Real.sqrt (G*y)*t-r)
    rw [sub_sq,mul_pow,Real.sq_sqrt gy] at w
    linarith only [w]
  have v : G*y*(1+t)+r^2*(1+1/t) < (H-y)*(m+k*y) := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hl.le)
    have f := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))
      (sub_nonneg.mpr hl.le)) u
    rcases a.eq_or_lt with rfl|e
    · exact mul_lt_mul_of_pos_left low (sub_pos.mpr hl)
    · linarith only [f,mul_le_mul_of_nonneg_left low.le (sub_nonneg.mpr b),
        mul_lt_mul_of_pos_left high (sub_pos.mpr e)]
  linarith only [z,v]

theorem Ends.between {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {a : Bid ℝ}
    (p : Price g z b a) (q : Rebate g z b a) (t : Ends b a) {y : ℝ}
    (yl : 0 ≤ y) (yh : y ≤ b.S-a.s) :
    a.G*y+2*a.r*Real.sqrt (a.G*y)+a.r^2 < (a.H-y)*(a.m₀+a.m₁*y) := by
  have h := mul_nonneg p.Gp.le yl
  rcases le_total y ((b.S-a.s)/3) with v|v
  · exact tangent t.p q.mq.le h (by linarith only [p.su]) yl v t.left t.left_mid
  · exact tangent t.q q.mq.le h (by linarith only [p.su]) v yh t.right_mid t.right

end Test

#print axioms Test.Ends.sound
#print axioms Test.Ends.between
end Erdos1020.Slice.Traces.Peak
