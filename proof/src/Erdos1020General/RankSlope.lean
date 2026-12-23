import Erdos1020General.RankDeviations

/-! The secant slope multiplied by the lower weight can be used as a probability, including a zero slope bound. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def tilt (m r : ℕ) (G : Family n) (H : Row n → ℝ) (Q : ℝ → ℝ) (k : ℝ) (Y : Row n) :=
  H Y*Q (w m r G H Y)/k

def earned (m r : ℕ) (G : Family n) (H : Row n → ℝ) (P Q : ℝ → ℝ) :=
  ip (r-1) H fun Y => Curve.income (inclusion m r) (energy m r G H) P Q (w m r G H Y)

variable {c h v a k s u : ℝ} {P Q : ℝ → ℝ} {Y : Row n}
    (p : Pair (m+1) r G H) (g : Curve.Quote c h (inclusion m r) v a k s u P Q)

include p g

theorem tilt_cap (Y : Row n) :
    0 ≤ H Y * Q (w m r G H Y) ∧ H Y*Q (w m r G H Y) ≤ k := by
  have t := g.cap (w m r G H Y)
  exact ⟨mul_nonneg (p.range Y).1 t.1,(mul_le_of_le_one_left t.1 (p.range Y).2).trans t.2⟩

theorem tilt_prob : Probability (r-1) (tilt m r G H Q k) := fun Y _ =>
  ⟨div_nonneg (tilt_cap p g Y).1 g.cost,div_le_one_of_le₀ (tilt_cap p g Y).2 g.cost⟩

theorem tilt_id (Y : Row n) : k*tilt m r G H Q k Y = H Y*Q (w m r G H Y) := by
  have t := tilt_cap p g Y
  rcases g.cost.eq_or_lt with e|e
  · rw [← e,zero_mul]
    exact le_antisymm t.1 (t.2.trans e.ge)
  exact mul_div_cancel₀ _ e.ne'

omit g in
theorem tilt_support (f : Frame m r M T) (cap : Cap m r G H c h)
    (hy : Y ∈ space (r-1) (Fin n)) (pos : 0 < tilt m r G H Q k Y) :
    0 ≤ Z m r G H Y := by
  rw [← w_id f.hm f.hr]
  apply mul_nonneg (incl_pos f.hm f.hr).le
  apply (cap Y hy _).1
  rcases (p.range Y).1.eq_or_lt with t|t
  · simp [tilt,← t] at pos
  exact t

set_option maxHeartbeats 900000 in
theorem earned_piece (f : Frame m r M T) (hy : Y ∈ space (r-1) (Fin n)) :
    let V := energy m r G H
    let l := inclusion m r
    let W := tilt m r G H Q k Y
    let D₀ := diffScale m r
    let t := w m r G H Y
    H Y * Curve.income l V P Q t ≤
      H Y * (Z m r G H Y * keep m r G H P Q Y+odds m r*response m r G H Y*Q t) +
      l*D₀*k * (xParam m*rate n r*(linear m r G H Y*lastProduct m r G H (tilt m r G H Q k) Y) -
        projected m r G H Y * W) := by
  have v : 0 ≤ energy m r G H := (nonneg _ _).trans (L_sq f G H).le
  have z := mul_nonneg (mul_nonneg (mul_nonneg (incl_pos f.hm f.hr).le
    (sub_nonneg.mpr (diff_one f.hm f.hr))) v) (tilt_cap p g Y).1
  have e : Z m r G H Y*keep m r G H P Q Y =
      Curve.income (inclusion m r) (energy m r G H) P Q (w m r G H Y) -
        inclusion m r*energy m r G H*Q (w m r G H Y) := by
    unfold keep Curve.retained Curve.income
    rw [← w_id f.hm f.hr]
    ring
  dsimp only [lastProduct,projected]
  rw [e,response_id f G H hy]
  unfold corr
  generalize hp : prod m r G H = J
  have u := congrArg (fun y => inclusion m r*diffScale m r*
    (xParam m*rate n r*linear m r G H Y*Z m r G H Y-K r univ J Y)*y) (tilt_id p g Y)
  linarith only [u,z]

#print axioms tilt_prob
#print axioms tilt_support
#print axioms earned_piece
end Erdos1020.Slice.Traces.Low
