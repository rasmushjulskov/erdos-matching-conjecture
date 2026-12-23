import Erdos1020General.OuterHalfParent
import Erdos1020General.OuterExperiment

/-! Cancel the two mixed errors by centering the scalar contraction at one half. Both error prices remain free. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {a : Fin n → ℝ} {Y : Row n} {u v s : ℝ} {Z B : Row n → ℝ}

theorem first_error (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (s : ℝ) (Z : Row n → ℝ) :
    cutScale n r*JointAvg r (debit a s Z) =
      -(ip r (lin a) (disturbed a s Z))-1/2*ip r (lin a) Z := by
  unfold debit
  rw [JointAvg.sub,JointAvg.scale,JointAvg.scale,mul_sub,mul_left_comm,mul_left_comm (cutScale n r),
    return_label hr hn ha,return_increment hr hn ha,neg_one_mul]

theorem averaged_debit (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (p : 0 < v) (b : Probability (r-1) B) (ok : Supports r a s Z B) :
    -(ip r (lin a) (disturbed a s Z))-1/2*ip r (lin a) Z ≤
      inflation n r*variance r a*mean (r-1) B+v/4*variance r a+(1/(4*v)+1/4)*cut r Z := by
  have e := avg_mono (A := space (r-1) (Fin n)) fun Y hy => parent_charge hr hn ha hy p b ok
  rw [avg_mul_left,avg_add,avg_add,avg_mul_left,avg_mul_left,avg_mul_left,avg_mul_left,avg_mul_left] at e
  have w : cutScale n r*JointAvg r (debit a s Z) ≤
      inflation n r*variance r a*mean (r-1) B+v/4*cut r (lin a)+(1/(4*v)+1/4)*cut r Z := by
    rw [cut,cut,couples (by omega) hn.le,couples (by omega) hn.le,couples (by omega) hn.le]
    exact e
  rwa [first_error hr hn ha,cut_lin hr hn ha] at w

theorem avg_negate {α : Type*} (A : Finset α) (f : α → ℝ) :
    (avg A fun i => -(f i)) = -(avg A f) := by
  rw [avg,avg,sum_neg_distrib,neg_div]

theorem second_error (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0) (p : 0 < u)
    (s : ℝ) (Z : Row n → ℝ) :
    -(ip r (lin a) (badPart a s)) ≤ -(ip r (lin a) (disturbed a s Z))-1/2*ip r (lin a) Z+
      u/4*variance r a+1/(4*u)*ip r Z Z := by
  have e := avg_mono (A := space r (Fin n)) fun X _ => half_lost (lin a X) s (Z X) p
  simp only [avg_negate,avg_mul_left,avg_add,avg_sub] at e
  rw [variance_eq (by omega) hn ha]
  simp only [ip,dot,disturbed,badPart,mean,← sq]
  exact e

theorem half_bound (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0) (pu : 0 < u)
    (pv : 0 < v) (b : Probability (r-1) B) (ok : Supports r a s Z B) :
    -(ip r (lin a) (badPart a s)) ≤ inflation n r*variance r a*mean (r-1) B+
      ((u+v)/4)*variance r a+1/(4*u)*ip r Z Z+(1/(4*v)+1/4)*cut r Z := by
  linarith only [averaged_debit hr hn ha pv b ok,second_error hr hn ha pu s Z]

theorem parent_support {l : ℕ} {w : Report} {b : Experiment l n} (h : Success r w b)
    {i : Fin l} (hi : i ∈ b.D) : Supports (r-1) b.a (b.S i) (b.Z i) (b.B i) := by
  intro X hx Y hy ok
  exact h.test _ hi _ hx (by rw [h.insert _ hi _ hx _ hy ok]; norm_num)

theorem half_marks {l m : ℕ} {w : Report} {b : Experiment l n}
    (h : Observed m r w b) (pu : 0 < u) (pv : 0 < v) :
    (avg b.D fun i => (-1)*ip (r-1) (lin b.a) (badPart b.a (b.S i))) ≤
      inflation n (r-1)*b.V r*w.p'+((u+v)/4)*b.V r+1/(4*u)*b.norm r+(1/(4*v)+1/4)*b.derivative r := by
  have hr := h.shape.hr
  have hn := h.shape.room
  have e := avg_mono (A := b.D) fun i hi => half_bound (by omega : 2 ≤ r-1) (by omega) h.zero pu pv
    (h.success.lower i hi) (parent_support h.success hi)
  simp only [avg_add,avg_mul_left,avg_const h.ne,h.success.p'] at e
  simp only [neg_one_mul]
  exact e

#print axioms first_error
#print axioms averaged_debit
#print axioms second_error
#print axioms half_bound
#print axioms half_marks
end Erdos1020.Slice.Traces.Outer
