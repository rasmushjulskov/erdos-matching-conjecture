import Erdos1020General.RankTurn

/-! Apply both last-degree bounds to the deletion identity. The upper payment cancels without a loss in its coefficient. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

abbrev Fits (d : Plan ℝ) (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  Prices d m r (excess r G H) (mean (r-1) H) (energy m r G H)

def lag (m r : ℕ) (G : Family n) (H : Row n → ℝ) (u : ℝ) :=
  paidGap m r G H + upWeight m r*xParam m*u

theorem ignore_scale {L v D₀ : ℝ} (g : 0 ≤ D₀) (h : D₀ ≤ 1) (v0 : 0 ≤ v)
    (l : L ≤ v) : D₀*L ≤ v :=
  (mul_le_mul_of_nonneg_left l g).trans (mul_le_of_le_one_left v0 h)

theorem purchase_label (q : Scene m r M T G H) (ha : Final i) {d : Plan ℝ}
    (a : Fits d m r G H) {c : ℝ} (c0 : 0 ≤ c)
    (l : lowWeight (m+1) r * energy m r G H-c ≤
      gap m r * ip (r-1) H (linear m r G H)) :
    lowWeight (m+1) r*(d.cut (energy m r G H)-meanSignal m r i G H) ≤ d.nu*c := by
  have hr := q.f.hr
  have hm := q.hm
  have h := q.o.toPair
  have o := last_le q.f.hm (by omega) q.f.ground ha h
  have h0 := sub_nonneg.mpr o.2.1
  have g := gap_positive q.f.hm hr
  have j : gap m r ≤ 1 := sub_le_self _ (by positivity)
  have w := (point q.f (by omega) q.o).trans a.s
  apply purchase (low_pos (by omega) (by omega)) h0 a c0
  · have z := first_degree q.f ha h (s := d.S)
      (fun j => (label_cap q.f q.o j).trans w)
    exact l.trans (ignore_scale g.le j
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) a.s0) h0) z)
  obtain ⟨t,t0,ts,tg,k⟩ := a.rebate
  have w1 := (marked_cap q t0 ts tg).trans
    ((sub_le_sub_right (point q.f (by omega) q.o) _).trans k)
  have m1 := marked_degree q.f ha h
  have r1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w1 (Nat.cast_nonneg (r-1))) h0
  have u := (avg_range (S := space (r-1) (Fin n)) fun i _ => q.o.range i).2
  have l1 := div_le_self (mul_nonneg m1.1 (sub_nonneg.mpr u))
    (le_add_of_nonneg_right (x_pos q.f.hm).le)
  have r2 := l1.trans (mul_le_mul_of_nonneg_right w1 (sub_nonneg.mpr u))
  exact l.trans (ignore_scale g.le j
    (le_max_of_le_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) a.q0) h0))
    (m1.2.trans (max_le_max r1 r2)))

theorem lag_cost (f : Frame m r M T) (p : Pair (m+1) r G H)
    {t u : ℝ} (t0 : 0 ≤ t)
    (h : lo r (n-r)^2*higherLoss m r G H * (excess r G H * (1-excess r G H)) ≤ t^2)
    (e : -excess r G H * avgSlack m r G H + t ≤ xParam m*u) :
    lowWeight (m+1) r * energy m r G H-lag m r G H u ≤
      gap m r * ip (r-1) H (linear m r G H) := by
  have hr := f.hr
  have t := gap_residual f p t0 h
  have z := gap_projection f G H
  dsimp only at z
  rw [ip_tail f.within.le] at z
  have a := up_nonneg f.hm (by omega : 2 ≤ r)
  unfold lag paidGap
  linarith only [z,mul_le_mul_of_nonneg_left t a,mul_le_mul_of_nonneg_left e a]

#print axioms purchase_label
#print axioms lag_cost
end Erdos1020.Slice.Traces.Low
