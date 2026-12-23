import Erdos1020General.OuterThin

/-! The mixed cubic contribution gains the weighted covariance on the complementary part of the row distribution. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment
variable {l : ℕ} {v : Report} {b : Experiment l n}

variable {j : Row n → ℝ} {β : ℝ}

theorem reward_complement (h : Observed m r v b) (t : Portion r b j)
    (lt : mean (r-1) j < 1) (u : β*(1-mean (r-1) j) ≤ ip (r-1) (lin b.a) j) :
    mean (r-1) (fun X => (1-j X)*(lin b.a X*b.reward (lin b.a X))) ≤
      -(β*mean (r-1) (fun X => (1-j X)*b.reward (lin b.a X))) := by
  let D := space (r-1) (Fin n)
  let w := fun X => 1-j X
  let g := lin b.a
  let y := fun X => b.reward (g X)
  have hn := h.shape.room
  have ne : D.Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  have p : ∀ X ∈ D, 0 ≤ w X := fun X hx => sub_nonneg.mpr (t.range X hx).2
  have z := opposite D w g y p (fun _ _ _ _ e => reward_order h e)
  have q : avg D w = 1-mean (r-1) j := by unfold w;rw [avg_sub,avg_const ne];rfl
  have f : avg D (fun X => w X*g X) = -(ip (r-1) g j) := by
    unfold w
    simp only [sub_mul,one_mul,avg_sub,show avg D g = 0 from L_mean h,zero_sub]
    rw [ip,comm]; rfl
  have a : 0 ≤ avg D (fun X => w X*y X) :=
    div_nonneg (sum_nonneg fun X hx => mul_nonneg (p _ hx) (reward_nn h _)) (by positivity)
  rw [q,f] at z
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  apply le_trans z
  change -(ip (r-1) g j)*_ ≤ _*(-(β*avg D (fun X => w X*y X)))
  change β*(1-mean (r-1) j) ≤ ip (r-1) g j at u
  linarith only [mul_le_mul_of_nonneg_right u a]

theorem mixed_lower (h : Observed m r v b) (t : Portion r b j)
    {i : Fin n} (p : 0 ≤ b.a i) (lt : mean (r-1) j < 1)
    (u : β*(1-mean (r-1) j) ≤ ip (r-1) (lin b.a) j) :
    β*b.paid r-(lambda m r+β)*b.due r j ≤ b.mixed r := by
  let y := fun X => b.reward (lin b.a X)
  have q : mean (r-1) (fun X => j X*(lin b.a X*y X)) ≤ lambda m r*b.due r j := by
    rw [due,mean,mean,← avg_mul_left]
    refine avg_mono fun X hx => ?_
    rcases le_total (lin b.a X) (lambda m r) with w|w
    · have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w (reward_nn h (lin b.a X)))
        (t.range X hx).1
      unfold y
      linarith only [a]
    unfold y
    rw [reward_support h p w]
    ring_nf
    exact le_rfl
  have e := reward_complement h t lt u
  unfold y at q
  simp only [mean,sub_mul,one_mul,avg_sub] at e
  rw [paid_mean,signed_mean h]
  unfold ip dot due mean at *
  linarith only [e,q]

theorem due_cap (h : Observed m r v b) (t : Portion r b j) {z c : ℝ}
    (mz : mean (r-1) j ≤ c^2) (sz : 0 ≤ c) (u : MS b.D b.S ≤ z)
    (e : b.norm r ≤ (xParam m)^2*(z-MS b.D b.S)) :
    b.due r j ≤ xParam m*c*z/2 := by
  have x := x_pos h.shape.hm
  have p : 0 ≤ MS b.D b.S := variance_nn _ _
  have g : 0 ≤ mean (r-1) j := t.range.mean_range.1
  have v := sub_nonneg.mpr u
  apply le_of_sq_le_sq _ (by have := p.trans u; positivity)
  refine (due_le h t).trans (le_trans (mul_le_mul_of_nonneg_left e (mul_nonneg g p)) ?_)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mz p)
    (by positivity : 0 ≤ (xParam m)^2*(z-MS b.D b.S))) ?_
  linarith only [sq_nonneg (xParam m*c*(z-2*MS b.D b.S))]

end Experiment

#print axioms Experiment.reward_complement
#print axioms Experiment.mixed_lower
#print axioms Experiment.due_cap
end Erdos1020.Slice.Traces.Outer
