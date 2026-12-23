import Erdos1020General.RankError

/-! Average the priced secant over the extensions of a parent. The two centered increments retain their covariance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def response (m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  extend Y fun X => Outer.increment (linear m r G H) X Y * Outer.increment (slack m r G H) X Y

def revenue (m r : ℕ) (G : Family n) (H : Row n → ℝ) (P Q : ℝ → ℝ) :=
  mean (r-1) fun Y => H Y * (Z m r G H Y * keep m r G H P Q Y +
    odds m r * response m r G H Y * Q (w m r G H Y))

def held (m r : ℕ) (G : Family n) (H : Row n → ℝ) (P Q : ℝ → ℝ) :=
  ip (r-1) H (keep m r G H P Q)

def discount (m r : ℕ) (G : Family n) (H : Row n → ℝ) (P Q : ℝ → ℝ) (a : ℝ) (Y : Row n) :=
  H Y*(a-keep m r G H P Q Y)

theorem bilinear {Y : Row n} (hr : 1 ≤ Yᶜ.card)
    (F J : Row n → ℝ) (c h v p q : ℝ) :
    extend Y (fun X => h*(c-v*Outer.increment F X Y)*(p-q*Outer.increment J X Y)) =
      h*(c*p+v*extend Y (fun X => Outer.increment F X Y * Outer.increment J X Y)*q) := by
  have z (f : Row n → ℝ) : extend Y (fun X => Outer.increment f X Y) = 0 := by
    unfold Outer.increment extend
    rw [avg_sub,avg_const (powersetCard_nonempty.mpr hr),sub_self]
  rw [← add_zero (h*_),← mul_zero (-(h*v*p)),← z F,← sub_zero (_+_),← mul_zero (h*c*q),← z J,
    ← extend_constant (Y := Y) hr (c*p)]
  unfold extend
  rw [← avg_mul_left,← avg_mul_right,← avg_add,← avg_mul_left,← avg_mul_left,
    ← avg_mul_left,← avg_add,← avg_sub]
  exact avg_congr fun I _ => by ring

variable (f : Frame m r M T)
include f

theorem bill_mean (G : Family n) (H : Row n → ℝ) (P Q : ℝ → ℝ) :
    JointAvg r (bill m r G H P Q) = revenue m r G H P Q +
      ip (r-1) (fun Y => H Y * keep m r G H P Q Y) (eps m r G H) := by
  have hr := f.hr
  rw [couples (by omega) f.within.le]
  unfold revenue mean ip dot
  rw [← avg_add]
  apply avg_congr
  intro Y hy
  dsimp only [bill,flow,response]
  rw [bilinear (card_pos.mpr (Clip.space_free f.within hy)),z_eps f G H hy]
  ring

theorem revenue_upper (p : Pair (m+1) r G H) (ls : LSStatement m r)
    {c h v a k s u : ℝ} {P Q : ℝ → ℝ}
    (cap : Cap m r G H c h) (g : Curve.Quote c h (inclusion m r) v a k s u P Q) :
    revenue m r G H P Q ≤ a*ip r (nested (r-1) H) (slack m r G H) +
      ip (r-1) (discount m r G H P Q a) (eps m r G H)+fee m r G H k := by
  have b := bill_cost f p cap g
  have h := flow_ceiling f p ls g.high
  have e : ip (r-1) (discount m r G H P Q a) (eps m r G H) =
      a*ip (r-1) H (eps m r G H) -
      ip (r-1) (fun Y => H Y * keep m r G H P Q Y) (eps m r G H) := by
    unfold ip dot
    rw [← avg_mul_left,← avg_sub]
    exact avg_congr fun Y _ => by unfold discount; ring
  rw [bill_mean f] at b
  rw [e]
  linarith only [b,h]

#print axioms bill_mean
#print axioms revenue_upper
end Erdos1020.Slice.Traces.Low
