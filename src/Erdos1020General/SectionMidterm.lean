import Erdos1020General.SectionMidpoint

/-! Evaluate the centered mixed term using the true deletion loss. In
the final estimate the preceding identity allows the loss to be bounded from below. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

theorem ip_tail (hn : r ≤ n) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    let V := gapField r G H
    ip r V (linear k r G H) =
      ip r V (slack k r G H) - excess r G H * avgSlack k r G H - ip r V (tail k r G H) := by
  dsimp only
  rw [← gap_mean hn]
  unfold ip dot mean
  rw [← avg_mul_right,← avg_sub,← avg_sub]
  exact avg_congr fun X _ => by unfold tail; ring

theorem V_middle (f : Frame k r M T) (p : OnLine (k+1) r G H) :
    let Q := middle k r (upperTest k r G H)
    let V := gapField r G H
    let B := lowWeight k r
    let b := lowWeight (k+1) r
    let e := excess r G H
    let c := c₁ n k r
    ip r V Q = b*(1+c)*ip r V (tail k r G H) +
      c*(B*defect r H - (B-b)*e*(1-e) -
        b*(ip r V (slack k r G H)-e*avgSlack k r G H)) := by
  let V := gapField r G H
  let Z := upperTest k r G H
  let b := lowWeight (k+1) r
  let c := c₁ n k r
  have hr := f.hr
  have e : ip r V (middle k r Z) =
      b*ip r V (tail k r G H) + c*(cov r Z V - b*ip r V (linear k r G H)) := by
    unfold cov ip dot mean
    rw [← avg_mul_left,← avg_mul_left,← avg_sub,← avg_mul_left,← avg_sub,
      ← avg_mul_left,← avg_add]
    refine avg_congr fun X _ => ?_
    unfold middle Drest rest Z
    rw [D_test f.hm (by omega),label_lin f.hm (by omega)]
    unfold b c tail linear mean
    ring
  dsimp only [V,Z,b,c] at e
  dsimp only
  rw [e,ip_tail f.within.le,VT (by omega) f.within.le p]
  ring

def Mid (n k r : ℕ) (h e u P D vj : ℝ) :=
  let c := c₁ n k r
  let d := c₂ n k r
  let B := lowWeight k r
  let b := lowWeight (k+1) r
  ∀ t : ℝ, 0 ≤ t →
    2*t*(b*(1+c)*vj +
      c*(B*(1-e)*saving k r h - (B-b)*e*(1-e)-b*(P-e*u))) ≤
    t^2*((1-e)*(e-saving k r h)) + d^2*(b^2*D)

theorem mid (f : Frame k r M T) (hk : 3 ≤ k) (p : OnLine (k+1) r G H) :
    let V := gapField r G H
    Mid n k r (mean (r-1) H) (excess r G H) (avgSlack k r G H)
      (ip r V (slack k r G H)) (higherLoss k r G H) (ip r V (tail k r G H)) := by
  intro V t ht
  have hr := f.hr
  have cp : 0 ≤ c₁ n k r := div_nonneg
    (mul_nonneg (lo_nonneg _ _) (sub_nonneg.mpr ((x_half f.hm).trans (by norm_num))))
    (by norm_num)
  have s := middle_young f hk G H t
  dsimp only at s
  rw [V_middle f p,V_square (by omega) f.within.le p.toPair] at s
  have h := defect_lower f.hm hr f.ground p
  have a := mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) cp)
      (low_pos f.hm (by omega : 2 ≤ r)).le)
  have l := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  dsimp only [V]
  linarith only [s,a,l]

#print axioms V_middle
#print axioms mid
end Erdos1020.Slice.Ordered.Sections
