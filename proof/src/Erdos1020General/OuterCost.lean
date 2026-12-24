import Erdos1020General.OuterTests

/-! First moment and second moment of the positive residual, in the same normalization as the parent bill. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment
variable {l : ℕ} {v : Report} {b : Experiment l n}

theorem ev_const (h : Observed m r v b) (c : ℝ) : b.ev r (fun _ _ => c) = c := by
  have hn := h.shape.room
  rw [ev_marks _ _ (fun _ => c) (by omega),avg_const h.ne]

theorem norm_eq (b : Experiment l n) (r : ℕ) :
    b.ev r (fun i X => b.Z i X^2) = b.norm r := by
  simp only [ev,mean,norm,ip,dot,sq]

theorem two_part (h : Observed m r v b) {z : ℝ} (p : 0 ≤ z)
    (u : b.norm r ≤ z^2) :
    2*b.ev r (fun i X => posPart (b.Z i X)) ≤ v.shiftCost + z := by
  have e := b.ev_sq r (fun _ _ => 1) (fun i X => |b.Z i X|)
  simp only [one_mul,one_pow,sq_abs,ev_const h,norm_eq] at e
  have d := le_of_sq_le_sq (e.trans u) p
  have t : 2*b.ev r (fun i X => posPart (b.Z i X)) =
      b.ev r b.Z + b.ev r (fun i X => |b.Z i X|) := by
    rw [← ev_mul,← ev_add]
    refine ev_congr fun i _ X _ => ?_
    unfold posPart
    rcases le_total 0 (b.Z i X) with j|j
    · rw [max_eq_left j,abs_of_nonneg j]; ring
    rw [max_eq_right j,abs_of_nonpos j]; ring
  exact t.trans_le (add_le_add h.drift.le d)

theorem signed_moment (h : Observed m r v b) :
    b.ev r (fun i X => b.S i*(lin b.a X*b.minus i X)) = b.mixed r := by
  have f : b.ev r (fun i X => b.S i*(lin b.a X*b.plus i X)-b.S i*(lin b.a X*b.minus i X)) =
      b.ev r (fun i X => (lin b.a X)^2*b.S i+lin b.a X*(b.S i)^2) := by
    refine ev_congr fun i _ X _ => ?_
    linarith only [congrArg (fun z => b.S i*(lin b.a X*z)) (b.decomposition i X)]
  have g : b.ev r (fun i X => lin b.a X*(b.S i)^2) = 0 := by
    simp only [ev,mean,avg_mul_right,show avg (space (r-1) (Fin n)) (lin b.a) = 0 from L_mean h,
      zero_mul,avg_const h.ne]
  rw [ev_sub,ev_add,centered_mark h,g,zero_add] at f
  exact (sub_eq_zero.mp f).symm

theorem upper_necessary (h : Observed m r v b) {z w : ℝ} (p : 0 ≤ z)
    (u : b.norm r ≤ z^2) (e : v.shiftCost+z ≤ w) :
    b.value r^2 - w*b.value r ≤ v.p*(b.V r-b.first r+b.paid r) := by
  have g : 0 ≤ b.value r := ev_nn fun _ _ _ _ => b.plus_nn _ _
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right ((two_part h p u).trans e) g) _)
    (upper_price h)

end Experiment

#print axioms Experiment.ev_const
#print axioms Experiment.norm_eq
#print axioms Experiment.two_part
#print axioms Experiment.signed_moment
#print axioms Experiment.upper_necessary
end Erdos1020.Slice.Traces.Outer
