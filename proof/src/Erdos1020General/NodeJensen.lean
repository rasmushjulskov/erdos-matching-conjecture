import Erdos1020General.NodeDiscount

/-! Use a supporting line to retain the value of the price on the extensions of lower rows. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {p : Data}

variable (q : Scene m r M T G H)
include q

theorem norm0 : 0 ≤ norm m r G H := by
  have v : 0 ≤ energy m r G H := (nonneg _ _).trans (L_sq q.f G H).le
  have hm := q.hm
  have hr := q.f.hr
  exact mul_nonneg (low_pos (by omega) (by omega)).le
    (add_nonneg v (mul_nonneg (sq_nonneg _) (cost_pos q.f G H)))

theorem norm_bound : ip r (nested (r-1) H) (slack m r G H) ≤ norm m r G H := by
  have hr := q.f.hr
  have hm := q.hm
  have e := total_limit q.f (by omega) G H
  have h := (q.o.blend_prob (by omega) m q.f.hm).mean_range.1
  dsimp only at e
  have b := mul_nonpos_of_nonneg_of_nonpos h (u_neg q.f q.o)
  have t := mul_nonneg (up_nonneg q.f.hm (by omega : 2 ≤ r)) (pay_nonneg q.f q.ls q.o.toPair)
  unfold norm
  linarith only [b,t,e]

theorem tangent (p : Data) (k : ℕ) {x : ℝ} (pos : 0 ≤ x) :
    p.phi k x * mean (r-1) H - p.dd k [x,x] *
      (ip r (nested (r-1) H) (slack m r G H)-x * mean (r-1) H) ≤ value p k m r G H := by
  have hr := q.f.hr
  rw [← lower_identity q.f.within.le]
  unfold value ip dot mean
  rw [← avg_mul_left,← avg_mul_left,← avg_sub,← avg_mul_left,← avg_sub]
  apply avg_mono
  intro X hx
  dsimp only [weight]
  have z := q.o.lift (by omega) hx
  by_cases he : X ∈ G
  · have u := (q.o.localizes q.f.hm (by omega) q.f.ground q.ls X he).1
    have t := mul_le_mul_of_nonneg_left (p.support k (p.safe pos) (p.safe u)) z.1
    linarith only [t]
  have t := z.2
  rw [ind,ite_eq_right he] at t
  simp [le_antisymm t z.1]

theorem jensen (p : Data) (k : ℕ) (h : 0 < mean (r-1) H) :
    mean (r-1) H * p.phi k (norm m r G H / mean (r-1) H) ≤ value p k m r G H := by
  have u := div_nonneg (norm0 q) h.le
  apply le_trans _ (tangent q p k u)
  rw [div_mul_cancel₀ _ h.ne',mul_comm (mean _ H)]
  have neg : p.dd k [norm m r G H / mean (r-1) H,norm m r G H / mean (r-1) H] *
      (ip r (nested (r-1) H) (slack m r G H)-norm m r G H) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (p.dd_pos k (by simp [p.safe u])).le (sub_nonpos.mpr (norm_bound q))
  linarith only [neg]

def ceiling (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  let b := lowWeight (m+1) r
  let h := mean (r-1) H
  p.phi k 0*(b*energy m r G H + squarePrice (xParam m) (lo r (n-r)) b (higherLoss m r G H)) +
    avgSlack m r G H*(p.phi k 0*upWeight m r*excess r G H+h*p.phi k (norm m r G H/h))

theorem ceiling_bound (p : Data) (k : ℕ) (h : 0 < mean (r-1) H) :
    JointAvg r (earning p k m r G H) ≤ ceiling p k m r G H := by
  apply (upper q p k).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_left
    (add_le_add le_rfl (jensen q p k h)) (u_neg q.f q.o))

#print axioms norm_bound
#print axioms jensen
#print axioms ceiling_bound
end Erdos1020.Slice.Traces.Peak.Nodes
