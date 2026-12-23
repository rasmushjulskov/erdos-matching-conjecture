import Erdos1020General.OuterCost

/-! An antitone conditional mean recovers the part of the mixed moment outside the positive extension support. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment
variable {l : ℕ} {v : Report} {b : Experiment l n}

def reward (b : Experiment l n) (x : ℝ) :=
  avg b.D fun i => -(b.S i)*negPart (x+b.S i)

theorem reward_nn (h : Observed m r v b) (x : ℝ) : 0 ≤ b.reward x := by
  let c := negPart x
  have t : avg b.D (fun i => -(b.S i)*c) ≤ b.reward x := by
    refine avg_mono fun i _ => ?_
    rcases le_total 0 (b.S i) with s|s
    · exact mul_le_mul_of_nonpos_left (max_le_max (neg_le_neg (le_add_of_nonneg_right s)) le_rfl)
        (neg_nonpos.mpr s)
    exact mul_le_mul_of_nonneg_left (max_le_max (neg_le_neg (add_le_of_nonpos_right s)) le_rfl)
      (neg_nonneg.mpr s)
  rwa [avg_mul_right,avg_negate,h.center,neg_zero,zero_mul] at t

theorem reward_order (h : Observed m r v b) : Antitone b.reward := by
  intro x y le
  have flip (u z : ℝ) (uz : u ≤ z) :
      negPart (x+z)-negPart (y+z) ≤ negPart (x+u)-negPart (y+u) := by
    unfold negPart
    simp only [max_def]
    split_ifs <;> linarith
  let c := negPart (x+0)-negPart (y+0)
  rw [← sub_nonneg,reward,reward,← avg_sub]
  have z : avg b.D (fun i => -(b.S i)*c) = 0 := by
    rw [avg_mul_right,avg_negate,h.center,neg_zero,zero_mul]
  refine z.ge.trans (avg_mono fun i _ => ?_)
  rw [← mul_sub]
  rcases le_total 0 (b.S i) with p|p
  · exact mul_le_mul_of_nonpos_left (flip _ _ p) (neg_nonpos.mpr p)
  exact mul_le_mul_of_nonneg_left (flip _ _ p) (neg_nonneg.mpr p)

theorem reward_support (h : Observed m r v b) {j : Fin n} (p : 0 ≤ b.a j)
    {x : ℝ} (u : lambda m r ≤ x) : b.reward x = 0 := by
  refine (avg_congr (g := fun _ => 0) ?_).trans (avg_const h.ne 0)
  intro i hi
  have t := (h.order j).1 p i hi
  rw [negPart,max_eq_right (by linarith only [t,p,u]),mul_zero]

theorem paid_mean (b : Experiment l n) (r : ℕ) :
    b.paid r = mean (r-1) (fun X => b.reward (lin b.a X)) := ev_swap _ _ _

theorem signed_mean (h : Observed m r v b) :
    b.mixed r = -(ip (r-1) (lin b.a) (fun X => b.reward (lin b.a X))) := by
  rw [← signed_moment h,ev_swap,mean,ip,dot,← avg_negate]
  refine avg_congr fun X _ => ?_
  unfold reward
  rw [← avg_mul_left,← avg_negate]
  exact avg_congr fun _ _ => by unfold minus badPart;ring

theorem paid_bounds (h : Observed m r v b) {j : Fin n} (p : 0 ≤ b.a j) :
    0 ≤ b.paid r ∧ b.paid r ≤ (lambda m r-b.a j)*b.value r := by
  constructor
  · rw [paid_mean]
    exact div_nonneg (sum_nonneg fun X _ => reward_nn h _) (by positivity)
  rw [paid,← value_minus h,← ev_mul]
  refine ev_mono fun i hi X _ => ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [(h.order j).1 p i hi]) (b.minus_nn i X)

theorem opposite {α : Type*} (D : Finset α) (w g t : α → ℝ)
    (pos : ∀ i ∈ D, 0 ≤ w i) (h : ∀ i ∈ D, ∀ j ∈ D, g i ≤ g j → t j ≤ t i) :
    avg D w * avg D (fun i => w i*(g i*t i)) ≤
      avg D (fun i => w i*g i)*avg D (fun i => w i*t i) := by
  let f (i j) := w i*(w j*(g j*t j))+w j*(w i*(g i*t i))-
    (w i*g i)*(w j*t j)-(w j*g j)*(w i*t i)
  have z (i) (hi : i ∈ D) (j) (hj : j ∈ D) : f i j ≤ 0 := by
    have e : (g j-g i)*(t j-t i) ≤ 0 := by
      rcases le_total (g i) (g j) with l|l
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l) (sub_nonpos.mpr (h _ hi _ hj l))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (sub_nonneg.mpr (h _ hj _ hi l))
    unfold f
    linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pos i hi) (pos j hj)) e]
  have e : (avg D fun i => avg D fun j => f i j) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun i hi => div_nonpos_of_nonpos_of_nonneg
      (sum_nonpos (z i hi)) (by positivity)) (by positivity)
  simp only [f,avg_add,avg_sub,avg_mul_left,avg_mul_right] at e
  linarith only [e]

end Experiment

#print axioms Experiment.reward_nn
#print axioms Experiment.reward_order
#print axioms Experiment.reward_support
#print axioms Experiment.paid_bounds
#print axioms Experiment.signed_mean
#print axioms Experiment.opposite
end Erdos1020.Slice.Traces.Outer
