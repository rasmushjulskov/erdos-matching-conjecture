import Erdos1020General.RankBoundary

/-! The secant residual has the sign of the displacement. A square bounds the price error with the exact factor one quarter. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Curve

theorem error_fee {t k e b d : ℝ} (t0 : 0 < t) (k0 : 0 ≤ k)
    (sg : 0 ≤ d*b) (li : |b| ≤ k*|d|) :
    0 ≤ (t*d+e)*b + k/(4*t)*e^2 := by
  rcases k0.eq_or_lt with h|h
  · rw [← h,zero_mul] at li
    simp [← h,abs_nonpos_iff.mp li]
  have z : b^2 ≤ k*(d*b) := by
    have r := mul_le_mul_of_nonneg_right li (abs_nonneg b)
    rw [mul_assoc,← abs_mul d b,abs_of_nonneg sg,← sq,sq_abs] at r
    exact r
  rw [div_mul_eq_mul_div,add_div' _ _ _ (by positivity : 4*t ≠ 0)]
  apply div_nonneg _ (by positivity)
  apply (mul_nonneg_iff_of_pos_left h).mp
  linarith only [sq_nonneg (2*t*b+k*e),mul_le_mul_of_nonneg_left z (sq_nonneg t)]

def Cap (m r : ℕ) (G : Family n) (H : Row n → ℝ) (c h : ℝ) :=
  ∀ Y ∈ space (r-1) (Fin n), 0 < H Y →
    0 ≤ w m r G H Y ∧ ∀ X ∈ space r (Fin n), Y ∈ layer (r-1) X →
      slack m r G H X ≤ c+h*w m r G H Y

def keep (m r : ℕ) (G : Family n) (H : Row n → ℝ) (P Q : ℝ → ℝ) (Y : Row n) :=
  Curve.retained (inclusion m r) P Q (w m r G H Y)

def bill (m r : ℕ) (G : Family n) (H : Row n → ℝ) (P Q : ℝ → ℝ) (X Y : Row n) :=
  H Y * flow m r G H X Y *
    (keep m r G H P Q Y-Q (w m r G H Y)*Outer.increment (slack m r G H) X Y)

def fee (m r : ℕ) (G : Family n) (H : Row n → ℝ) (k : ℝ) :=
  k/(4*odds m r)*JointAvg r (fun X Y => noise m r G H X Y ^ 2)

variable (f : Frame m r M T)
include f

theorem bill_cost (p : Pair (m+1) r G H)
    {c h v a k s u : ℝ} {P Q : ℝ → ℝ}
    (cap : Cap m r G H c h) (g : Quote c h (inclusion m r) v a k s u P Q) :
    JointAvg r (bill m r G H P Q) ≤
      paid m r G H (fun X => P (slack m r G H X))+fee m r G H k := by
  have t := odds_pos f.hm f.hr
  unfold paid fee
  rw [← JointAvg.scale,← JointAvg.add]
  apply JointAvg.mono
  intro X hx Y hy
  have ly : Y ∈ space (r-1) (Fin n) :=
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩
  have e := mul_nonneg (div_nonneg g.cost (by positivity : 0 ≤ 4*odds m r))
    (sq_nonneg (noise m r G H X Y))
  rcases (p.range Y).1.eq_or_lt with z|z
  · simpa only [bill,← z,zero_mul,zero_add] using e
  have i := (cap Y ly z).2 X hx hy
  have l := g.lip (w m r G H Y) (slack m r G H X)
  rw [abs_sub_comm (slack m r G H X)] at l
  have j := error_fee (e := noise m r G H X Y) t g.cost (g.signs _ _ i) l
  rw [← flow_insert f G H ly] at j
  have z1 := mul_nonneg z.le j
  have z2 := mul_nonneg (sub_nonneg.mpr (p.range Y).2) e
  have p1 : P (slack m r G H X) = keep m r G H P Q Y-
      Q (w m r G H Y)*Outer.increment (slack m r G H) X Y+
      error P Q (w m r G H Y) (slack m r G H X) := by
    unfold keep Curve.retained error Outer.increment
    change _ = _ - _ * (_ - Z m r G H Y) + _
    rw [← w_id f.hm f.hr G H Y]
    ring
  dsimp only [bill]
  rw [p1]
  linarith only [z1,z2]

#print axioms error_fee
#print axioms bill_cost
end Erdos1020.Slice.Traces.Low
