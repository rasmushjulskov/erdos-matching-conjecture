import Erdos1020General.SectionMidterm

/-! Bound the centered product norm by two weighted squares. The free
parameter will allow a rational bound independent of the variance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

theorem weighted_sq {w A : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (ha : 0 ≤ 2*A-1)
    (l t : ℝ) :
    let C := 2*A-1
    let T := A+(1-A)*w
    ((T-A)*l)^2 ≤ A^2*l^2 - 2*C*t*(T*l) + C*t^2*(w+C*(1-w)) := by
  dsimp only
  linarith only [mul_nonneg (mul_nonneg ha hw) (sq_nonneg (l-t)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (A*l-(2*A-1)*t)),
    mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hu)) (sq_nonneg ((1-A)*l))]

theorem weighted_point (r0 : 1 ≤ r) (ha : 0 ≤ 2*upWeight k r-1) (p : Pair (k+1) r G H)
    (t : ℝ) (X : Row n) (hx : X ∈ space r (Fin n)) :
    let A := upWeight k r
    let C := 2*A-1
    let L := linear k r G H X
    let T := upperTest k r G H X
    ((T-A)*L)^2 ≤ A^2*L^2 - 2*C*t*(T*L) +
      C*t^2*(nested (r-1) H X + C*gapField r G H X) := by
  have h := p.lift r0 hx
  by_cases g : X ∈ G
  · have gg : ind G X = 1 := by simp [ind,g]
    have w := weighted_sq h.1 (h.2.trans gg.le) ha (linear k r G H X) t
    dsimp only [upperTest,blend,gapField] at w ⊢
    rw [gg,mul_one]
    rw [upWeight,sub_sub_cancel] at w
    exact w
  have z : ind G X = 0 := by simp [ind,g]
  have e := le_antisymm (h.2.trans z.le) h.1
  simp only [upperTest,blend,gapField,z,e]
  exact le_of_eq (by ring)

variable (f : Frame k r M T)
include f

theorem product_id (G : Family n) (H : Row n → ℝ) :
    let A := upWeight k r
    let b := lowWeight (k+1) r
    let v := energy k r G H
    let Y := prod k r G H
    mean r (fun X => ((upperTest k r G H X-A)*linear k r G H X)^2) =
      b^2 * (ip r Y Y + v^2) := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have ne : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using f.within.le)
  have e := prod_mean f G H
  generalize he : energy k r G H = v
  have e' : 2*v*mean r (prod k r G H) = 0 := by rw [e,mul_zero]
  dsimp only
  rw [← add_zero (ip r _ _ + _),← e']
  unfold mean ip dot
  rw [← avg_const ne (v^2),← avg_add,← avg_mul_left,← avg_add,← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [prod,he]
  field_simp
  ring

theorem product_norm (p : Pair (k+1) r G H) (ha : 0 ≤ 2*upWeight k r-1) (t : ℝ) :
    let A := upWeight k r
    let C := 2*A-1
    let b := lowWeight (k+1) r
    let v := energy k r G H
    let Y := prod k r G H
    b^2*(ip r Y Y + v^2) ≤ A^2*v - 2*C*t*(b*v) +
      C*t^2*(mean (r-1) H + C*excess r G H) := by
  have hr := f.hr
  have h := avg_mono (weighted_point (by omega) ha p t)
  dsimp only at h ⊢
  simp only [avg_add,avg_sub,avg_mul_left] at h
  rw [← product_id f,← lower_identity f.within.le H,← gap_mean f.within.le,
    ← LT f,← L_sq f]
  unfold ip dot mean
  simpa only [sq] using h

#print axioms weighted_sq
#print axioms product_id
#print axioms product_norm
end Erdos1020.Slice.Ordered.Sections
