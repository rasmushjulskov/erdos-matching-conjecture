import Erdos1020General.OuterExpect

/-! First and second moments of the two parts of the common label sum plus its independent shift. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment
variable {l : ℕ} {v : Report} {b : Experiment l n}

theorem decomposition (b : Experiment l n) (i : Fin l) (X : Row n) :
    b.plus i X-b.minus i X = lin b.a X+b.S i := by
  unfold plus minus goodPart badPart posPart negPart
  rcases le_total 0 (lin b.a X+b.S i) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem plus_nn (b : Experiment l n) (i : Fin l) (X : Row n) : 0 ≤ b.plus i X := le_max_right _ _
theorem minus_nn (b : Experiment l n) (i : Fin l) (X : Row n) : 0 ≤ b.minus i X := le_max_right _ _

theorem product_zero (b : Experiment l n) (i : Fin l) (X : Row n) :
    b.plus i X*b.minus i X = 0 := by
  unfold plus minus goodPart badPart posPart negPart
  rcases le_total 0 (lin b.a X+b.S i) with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),mul_zero]
  rw [max_eq_right h,zero_mul]

theorem L_mean (h : Observed m r v b) : mean (r-1) (lin b.a) = 0 := by
  have t := h.shape.room
  exact avg_lin (by rw [Fintype.card_fin]; omega) h.zero

theorem V_eq (h : Observed m r v b) : b.V r = mean (r-1) (fun X => lin b.a X^2) := by
  have t := h.shape.room
  have s := h.shape.hr
  exact variance_eq (by omega) (by omega) h.zero

theorem value_minus (h : Observed m r v b) : b.ev r b.minus = b.value r := by
  have t := h.shape.room
  have q : b.ev r (fun i X => b.plus i X-b.minus i X) =
      b.ev r (fun i X => lin b.a X+b.S i) := ev_congr fun i _ X _ => b.decomposition i X
  rw [ev_sub,ev_add,ev_rows _ _ _ h.ne,ev_marks _ _ _ (by omega),L_mean h,h.center,zero_add] at q
  exact (sub_eq_zero.mp q).symm

theorem centered_mark (h : Observed m r v b) (f : Row n → ℝ) :
    b.ev r (fun i X => f X*b.S i) = 0 := by
  rw [ev_swap]
  simp only [avg_mul_left,h.center,mul_zero]
  simp [mean,avg]

theorem bad_first (h : Observed m r v b) :
    -(b.ev r (fun i X => lin b.a X * b.minus i X)) = b.V r-b.first r := by
  have u : b.ev r (fun i X => lin b.a X*b.plus i X-lin b.a X*b.minus i X) =
      b.ev r (fun i X => lin b.a X^2+lin b.a X*b.S i) := by
    refine ev_congr fun i _ X _ => ?_
    rw [← mul_sub,decomposition]
    ring
  rw [ev_sub,ev_add,ev_rows _ _ _ h.ne,centered_mark h,add_zero,← V_eq h] at u
  unfold first
  linarith only [u]

theorem minus_sq (h : Observed m r v b) :
    b.ev r (fun i X => b.minus i X^2) = b.V r-b.first r + b.paid r := by
  rw [← bad_first h,paid,← ev_neg,← ev_add]
  refine ev_congr fun i _ X _ => ?_
  have z := congrArg (· * b.minus i X) (b.decomposition i X)
  linarith only [z,b.product_zero i X]

theorem half (h : Observed m r v b) {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    b.V r-b.first r ≤ inflation n (r-1)*b.V r*v.p'+
      ((u+t)/4)*b.V r+1/(4*u)*b.norm r+(1/(4*t)+1/4)*b.derivative r := by
  rw [← bad_first h,ev,← neg_one_mul,← avg_mul_left]
  exact half_marks h hu ht

end Experiment

#print axioms Experiment.decomposition
#print axioms Experiment.value_minus
#print axioms Experiment.centered_mark
#print axioms Experiment.bad_first
#print axioms Experiment.minus_sq
#print axioms Experiment.half
end Erdos1020.Slice.Traces.Outer
