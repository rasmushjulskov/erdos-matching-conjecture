import Erdos1020General.BitJoint

/-! Reconstruction of the two-feature covariance and linear forms
with a single unknown for the lower projection. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def active (r : ℕ) (G : Family n) (H : Row n → ℝ) : Fin 2 → Row n → ℝ :=
  ![ind G,nested (r-1) H]

theorem Frame.base_band (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let F := active r G H
    MatrixBand (lo r (n-r)) (hi r (n-r)) (newVar r F 1 (liftedVar m r H)) (W r F) (Z r F) := by
  have room : 2*r ≤ n := p.room.trans (by simpa using card_le_univ T)
  exact one_larger p.hr room (active r G H) 1 (p.lift_bound o)

theorem cov_self (r : ℕ) (G : Family n) :
    cov r (ind G) (ind G) = mean r (ind G)*(1-mean r (ind G)) := by
  have e : ip r (ind G) (ind G) = mean r (ind G) := by
    refine avg_congr fun X _ => ?_
    unfold ind
    split <;> norm_num
  rw [cov,e,mul_sub,mul_one]

theorem Frame.cov_base (p : Frame m r M T) (o : Pair (m+1) r G H) :
    cov r (ind G) (nested (r-1) H) = mean (r-1) H*(1-mean r (ind G)) := by
  have e : ip r (ind G) (nested (r-1) H) = mean r (nested (r-1) H) := by
    refine avg_congr fun X hx => ?_
    have hr := p.hr
    have t := o.lift (by omega) hx
    by_cases u : X ∈ G
    · simp [ind,u]
    simp only [ind,ite_eq_right u] at t ⊢
    rw [zero_mul]
    exact le_antisymm t.1 t.2
  rw [cov,e,lower_identity p.within.le]
  ring

theorem Frame.base_cross (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let V := nested (r-1) H
    linearGram r (ind G) V =
      (lowWeight (m+1) r * ip r V (lin (label m r G H)) -
        lowWeight m r * linearGram r V V)/upWeight m r := by
  have hr := p.hr
  have e := p.gram_test G H (nested (r-1) H)
  have z : mean r (lin (label m r G H)) = 0 := by
    rw [linear_mean p.within.le,lin,label_zero,mul_zero]
  rw [cov,z,mul_zero,sub_zero] at e
  intro V
  rw [eq_div_iff (up_pos p.hm (by omega : 2 ≤ r)).ne',← e]
  unfold linearGram
  rw [upperTest,lin_blend]
  unfold V ip
  rw [EMC.Spec.add,scale,scale]
  ring

theorem Frame.base_top (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let a := upWeight m r
    let b := lowWeight m r
    let V := nested (r-1) H
    linearGram r (ind G) (ind G) =
      (lowWeight (m+1) r^2 * energy m r G H - 2*a*b*linearGram r (ind G) V
        - b^2 * linearGram r V V)/a^2 := by
  have hr := p.hr
  have a := up_pos p.hm (by omega : 2 ≤ r)
  dsimp only
  rw [eq_div_iff (pow_ne_zero _ a.ne'),← scaled_energy p.hm (by omega) p.within,
    upperTest,gram_blend]
  ring

theorem Frame.base_energy (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let a := upWeight m r
    let b := lowWeight m r
    let g := mean r (ind G)
    let h := mean (r-1) H
    lowWeight (m+1) r^2 * energy m r G H ≤
      a^2*(g*(1-g)) + 2*a*b*(h*(1-g)) + b^2*liftedVar m r H := by
  have hr := p.hr
  have hn := p.within.le
  let V := nested (r-1) H
  have h := p.lift_bound o
  rw [cov,lower_identity hn] at h
  dsimp only
  rw [← scaled_energy p.hm (by omega) p.within]
  refine (linear_size (by omega) p.within _).2.trans ?_
  rw [cov,test_mean hn,upperTest,o.blend_square (by omega) hn,Score]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (lowWeight m r))]

#print axioms Frame.base_band
#print axioms Frame.cov_base
#print axioms Frame.base_cross
#print axioms Frame.base_top
#print axioms Frame.base_energy
end Erdos1020.Slice.Traces
