import Erdos1020General.OuterMixed

/-! Thin the positive extension support to the required mass. The centred mark shift has zero correlation with this choice. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment
variable {l : ℕ} {v : Report} {b : Experiment l n}

structure Portion (r : ℕ) (b : Experiment l n) (j : Row n → ℝ) : Prop where
  range : Probability (r-1) j
  hit : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), 0 < j X → b.Accepted i X

theorem portion (h : Observed m r v b) {u γ : ℝ} (p : 0 < u) (q : u ≤ v.u) (e : γ*v.u ≤ b.Y) :
    ∃ j, Portion r b j ∧ mean (r-1) j = u ∧ R r*γ*u ≤ ip (r-1) (lin b.a) j := by
  let j := fun X => (u/v.u)*b.J X
  have d := p.trans_le q
  have g : 0 < u/v.u := div_pos p d
  have k : u/v.u ≤ 1 := (div_le_one d).mpr q
  refine ⟨j,⟨?_,?_⟩,?_,?_⟩
  · intro X hx
    exact ⟨mul_nonneg g.le (h.range X hx).1,mul_le_one₀ k (h.range X hx).1 (h.range X hx).2⟩
  · intro i hi X hx w
    have z := pos_of_mul_pos_right w g.le
    exact h.success.test _ hi _ hx (by rw [h.success.link _ hi _ hx z]; norm_num)
  · unfold mean j
    rw [avg_mul_left,show avg (space (r-1) (Fin n)) b.J = v.u from h.parent_mean,
      div_mul_cancel₀ _ d.ne']
  change R r*γ*u ≤ dot _ (lin b.a) (fun X => u/v.u*b.J X)
  rw [comm,scale,show dot (space (r-1) (Fin n)) b.J (lin b.a) = _ from h.corr]
  calc
    _ = u/v.u*(R r*(γ*v.u)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (Rpos h.shape.hr).le) g.le

variable {j : Row n → ℝ}

theorem portion_first (h : Observed m r v b) (t : Portion r b j) :
    ip (r-1) (lin b.a) j ≤ b.ev r (fun i X => j X*b.plus i X) ∧
    b.ev r (fun i X => j X*b.plus i X) ≤ b.value r := by
  have s : b.ev r (fun i X => j X*(lin b.a X+b.S i)) = ip (r-1) (lin b.a) j := by
    have g : b.ev r (fun i X => j X*(lin b.a X+b.S i)) =
        b.ev r (fun i X => j X*lin b.a X+j X*b.S i) := ev_congr fun _ _ _ _ => mul_add _ _ _
    rw [g,ev_add,centered_mark h,add_zero,ev_rows _ _ _ h.ne,ip,comm]
    rfl
  rw [← s]
  exact ⟨ev_mono fun i _ X hx => mul_le_mul_of_nonneg_left (le_max_left _ _) (t.range _ hx).1,
    ev_mono fun i _ X hx => mul_le_of_le_one_left (b.plus_nn i X) (t.range _ hx).2⟩

def due (b : Experiment l n) (r : ℕ) (j : Row n → ℝ) :=
  mean (r-1) (fun X => j X*b.reward (lin b.a X))

theorem due_nn (h : Observed m r v b) (t : Portion r b j) : 0 ≤ b.due r j :=
  div_nonneg (sum_nonneg fun X hx => mul_nonneg (t.range X hx).1 (reward_nn h _)) (by positivity)

theorem due_le (h : Observed m r v b) (t : Portion r b j) :
    b.due r j^2 ≤ mean (r-1) j * MS b.D b.S * b.norm r := by
  have t1 : b.ev r (fun i X => j X*(b.S i)^2) = mean (r-1) j*MS b.D b.S := by
    rw [ev_swap]
    simp only [mean,avg_mul_left,avg_mul_right,MS]
  have t2 : b.due r j = b.ev r (fun i X => j X*(-(b.S i)*b.minus i X)) := by
    rw [ev_swap]
    simp only [due,minus,badPart,reward,avg_mul_left]
  rw [t2,← t1,← norm_eq]
  refine weight_test (fun i _ X hx => mul_nonneg (t.range _ hx).1 (sq_nonneg _))
    (fun _ _ _ _ => sq_nonneg _) ?_
  intro i hi X hx
  rcases (t.range X hx).1.eq_or_lt with q|q
  · rw [← q]; ring_nf;exact le_rfl
  have a := t.hit i hi X hx q
  unfold Accepted at a
  have z : (b.minus i X)^2 ≤ (b.Z i X)^2 := by
    by_cases sg : 0 ≤ lin b.a X+b.S i
    · rw [minus,badPart,negPart,max_eq_right (neg_nonpos.mpr sg),zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    apply pow_le_pow_left₀ (b.minus_nn i X) _ 2
    exact max_le (by linarith only [a]) (by linarith only [a,not_le.mp sg])
  rw [mul_pow,mul_pow,neg_sq,mul_assoc (j X) (b.S i^2)]
  exact mul_le_mul (sq_le q.le (t.range X hx).2)
    (mul_le_mul_of_nonneg_left z (sq_nonneg _))
    (by positivity) q.le

end Experiment

#print axioms Experiment.portion
#print axioms Experiment.portion_first
#print axioms Experiment.due_le
end Erdos1020.Slice.Traces.Outer
