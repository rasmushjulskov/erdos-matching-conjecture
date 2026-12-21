import Erdos1020General.SectionLimit

/-! Choose the square's center so the first variance cancels exactly.
The two mixed terms are still signed and can be priced separately. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

def offset (n k r : ℕ) (e : ℝ) :=
  (lowWeight k r + upWeight k r*e/(1+rate n r))/lowWeight (k+1) r

def Upper (n k r : ℕ) (e u m p D vj jz : ℝ) :=
  let q := offset n k r e
  let d := rate n r
  let A := upWeight k r
  let B := lowWeight k r
  let b := lowWeight (k+1) r
  (1+d)*q*(m+(1+B)*p-b*q*(1-e)-(1+B*e)*u-B*vj) + d*A*jz ≤
    (1+d)/4*(xParam k^2*D+u^2)

theorem offset_pos (hk : 2 ≤ k) (hr : 2 ≤ r) (n : ℕ) {e : ℝ} (he : 0 ≤ e) :
    0 < offset n k r e := by
  have hd : 0 ≤ rate n r := by unfold rate; positivity
  exact div_pos (add_pos_of_pos_of_nonneg (low_pos hk hr)
    (div_nonneg (mul_nonneg (up_nonneg hk hr) he) (by positivity))) (low_pos (by omega) hr)

theorem adjusted {b B d e g h u : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hg : g = 1-b+b*e) (hh : h = (1-b)*(1-e)) (hu : d*b*u = -(B-b)*(1-e)) :
    1+d-h-d*((1-B)+b*u) = (1+d)*b*((B+(1-B)*e/(1+d))/b) ∧ 1-g = b*(1-e) := by
  constructor
  · rw [mul_assoc,mul_div_cancel₀ _ hb.ne',mul_add (1+d),mul_div_cancel₀ _ (by positivity : (1+d) ≠ 0)]
    linarith only [hh,hu]
  linarith only [hg]

variable (f : Frame k r M T)
include f

theorem square_center (p : OnLine (k+1) r G H) :
    let b := lowWeight (k+1) r
    let d := rate n r
    let e := excess r G H
    let u := avgSlack k r G H
    1+d-mean (r-1) H-d*(upWeight k r+b*u) = (1+d)*b*offset n k r e ∧
      1-mean r (ind G) = b*(1-e) := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have d := rate_pos (by omega) f.within
  exact adjusted b d p.densities.1 p.densities.2
    (by rw [p.slack_mean f.within.le,mul_div_cancel₀ _ (mul_pos d b).ne'])

theorem square (ls : LSStatement k r) (p : OnLine (k+1) r G H) :
    let V := gapField r G H
    let U := slack k r G H
    Upper n k r (excess r G H) (avgSlack k r G H)
      (ip r (nested (r-1) H) U) (ip r V U) (higherLoss k r G H)
      (ip r V (tail k r G H)) (ip r (D r V) (prod k r G H)) := by
  have hr := f.hr
  let q := offset n k r (excess r G H)
  have a := missing_avg f.hm (by omega) f.within.le p.toPair q
  have h := boundary_pay f ls p.toPair
  obtain ⟨ce,ge⟩ := square_center f p
  dsimp only at a h
  rw [ge] at a
  rw [ce] at h
  have z := lost_eq f G H
  dsimp only at z
  have hd : 0 ≤ rate n r := by unfold rate; positivity
  have t := mul_le_mul_of_nonneg_left (distance_limit f G H)
    (by positivity : 0 ≤ (1+rate n r)/4)
  have eq := congrArg (fun w => (1+rate n r)*q*w) z
  unfold priceLoss at a
  dsimp only [q,Upper] at a h eq ⊢
  linarith only [a,h,t,eq]

#print axioms adjusted
#print axioms square_center
#print axioms square
end Erdos1020.Slice.Ordered.Sections
