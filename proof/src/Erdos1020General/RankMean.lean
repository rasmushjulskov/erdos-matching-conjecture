import Erdos1020General.RankLast

/-! The disjoint average off the last coordinate has an exact mean. Its variance is controlled by one positive factor times that mean. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

abbrev meanSignal (m r : ℕ) (i : Fin n) (G : Family n) (H : Row n → ℝ) :=
  average m r (excess r G H) (mean (r-1) H) (lastMean r i H)

theorem sample_variance {S : Row n} {J : Row n → ℝ} {M₀ C : ℝ} {t : ℕ}
    (room : r+t ≤ S.card) (h : avg (layer r S) J = M₀)
    (b : ∀ X ∈ layer r S, 0 ≤ J X ∧ J X ≤ C) :
    avg (layer t S) (fun Y => (K r S J Y-M₀)^2) ≤ Slice.factor S.card r t 1 * (C*M₀) := by
  let L := shift J M₀
  have he : (layer r S).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hc : Van S r 1 L := by
    apply Van.centered
    unfold L shift
    rw [avg_sub,h,avg_const he,sub_self]
  have e : dot (layer r S) L L ≤ C*M₀ := by
    have d : dot (layer r S) L L = avg (layer r S) (fun X => J X ^ 2)-M₀^2 := by
      have q := Outer.shift_square he J
      rw [h] at q
      simpa only [dot,L,shift,sq] using q
    rw [d]
    apply (sub_le_self _ (sq_nonneg _)).trans
    rw [← h,← avg_mul_left]
    exact avg_mono fun X hx => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (b X hx).2 (b X hx).1
  apply le_trans _ ((cross_bound room 1 L hc).trans
    (mul_le_mul_of_nonneg_left e (Outer.factor_nn _ _ _ _)))
  apply avg_mono
  intro Y hy
  have u := mem_powersetCard.mp hy
  have ne : (layer r (S \ Y)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_sdiff_of_subset u.1,u.2];omega)
  unfold K L shift
  rw [avg_sub,avg_const ne,sq]

variable (f : Frame m r M T)
include f

theorem signal_mean (i : Fin n) (G : Family n) (H : Row n → ℝ) :
    avg (layer r (ground i)) (signal m r i G H) = meanSignal m r i G H := by
  have hr := f.hr
  have t := split_avg i f.hm (by omega) f.ground H
  have h : gap m r * rate n r = xParam m := by
    rw [rate_eq f.hm hr f.ground,mul_div_cancel₀ _ (gap_positive f.hm hr).ne']
  have d : gap m r = 1-xParam m*(1-remR r) := by
    rw [gap,xParam,remR,R_eq hr,sub_sub_cancel]
  unfold signal liftDiff
  rw [avg_mul_left,primed_mean i (by omega) f.room_all,eq_sub_of_add_eq t.symm]
  exact average_eq (g := mean r (ind G)) (h := mean (r-1) H) (p := lastMean r i H)
    (b := lowWeight (m+1) r) (A := upWeight m r) (B := lowWeight m r)
    (by unfold upWeight;ring) d h

theorem sample_mean (i : Fin n) (G : Family n) (H : Row n → ℝ) :
    avg (layer (r-1) (ground i)) (estimate m r i G H) = meanSignal m r i G H := by
  have q := (sizes i f.hm f.hr f.ground).1
  exact (avg_disj_marginal _ _ _ q _).trans (signal_mean f i G H)

theorem spread (p : Pair (m+1) r G H) (ha : Final i) :
    let mu := meanSignal m r i G H
    avg (layer (r-1) (ground i)) (fun Y => (estimate m r i G H Y-mu)^2) ≤
      sigma2 m r * (signalCap n m r*mu) := by
  have q := (sizes i f.hm f.hr f.ground).1
  rw [← sigma_eq i f.hm f.hr f.ground,Slice.factor,mul_comm,← Slice.factor]
  exact sample_variance (by omega) (signal_mean f i G H) (fun X hx =>
    signal_range f.hm f.hr ha p hx)

#print axioms sample_variance
#print axioms signal_mean
#print axioms sample_mean
#print axioms spread
end Erdos1020.Slice.Traces.Low
