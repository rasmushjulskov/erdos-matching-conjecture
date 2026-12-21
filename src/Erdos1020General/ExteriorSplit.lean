import Erdos1020General.ExteriorLinear

/-! Pair the favorable parts of both tails with a single fourth moment.
The tangent tests below are the two Cauchy bounds with fixed multipliers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z L : Row n → ℝ} {a : ℝ}

structure Costs (r : ℕ) (W Z : Row n → ℝ) : Prop where
  range : Probability r W
  marked : ∀ X ∈ space r (Fin n), 0 ≤ Z X ∧ Z X ≤ 21/10
  loss : mean r Z ≤ 107/100*mean r W

def split (W Z L : Row n → ℝ) (X : Row n) := if 0 < L X then 5/2 * W X else Z X

theorem split_point {w z l : ℝ} (p : 0 ≤ w) (u : w ≤ 1) (q : 0 ≤ z)
    (v : z ≤ 21/10) (ha : 0 ≤ a) :
    let s := if 0 < l then (5:ℝ)/2*w else z
    s ≤ 5/2*w+z ∧ s*s ≤ 25/4*w+21/10*z ∧
    5*a*(l*w)-3/5*(l*z)-5/2*a^2*w-9/100*z ≤ s*l^2 := by
  dsimp only
  split_ifs with h
  · refine ⟨le_add_of_nonneg_right q,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_right u p,q]
    linarith only [mul_nonneg p (sq_nonneg (l-a)),mul_nonneg h.le q,q]
  have hl := le_of_not_gt h
  refine ⟨le_add_of_nonneg_left (by positivity),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right v q,p]
  linarith only [mul_nonneg q (sq_nonneg (l+3/10)),
    mul_nonpos_of_nonpos_of_nonneg hl (mul_nonneg ha p),mul_nonneg (sq_nonneg a) p]

theorem Costs.split_mean (h : Costs r W Z) (L : Row n → ℝ) :
    mean r (split W Z L) ≤ 357/100*mean r W := by
  have t : mean r (split W Z L) ≤ mean r (fun X => 5/2*W X+Z X) :=
    avg_mono fun X hx => (split_point (l := L X) (h.range X hx).1 (h.range X hx).2
      (h.marked X hx).1 (h.marked X hx).2 zero_le_one).1
  unfold mean at *
  rw [avg_add,avg_mul_left] at t
  have q := h.loss
  unfold mean at q
  linarith only [t,q]

theorem Costs.split_square (h : Costs r W Z) (L : Row n → ℝ) :
    ip r (split W Z L) (split W Z L) ≤ 8497/1000*mean r W := by
  have t : ip r (split W Z L) (split W Z L) ≤ mean r (fun X => 25/4*W X+21/10*Z X) :=
    avg_mono fun X hx => (split_point (l := L X) (h.range X hx).1 (h.range X hx).2
      (h.marked X hx).1 (h.marked X hx).2 zero_le_one).2.1
  have q := h.loss
  unfold mean at *
  rw [avg_add,avg_mul_left,avg_mul_left] at t
  linarith only [t,q]

theorem Costs.split_lower (h : Costs r W Z) (L : Row n → ℝ) (ha : 0 ≤ a) :
    5*a*ip r L W-3/5*ip r L Z-5/2*a^2*mean r W-963/10000*mean r W ≤
      ip r (split W Z L) (fun X => L X ^ 2) := by
  have t : mean r (fun X => 5*a*(L X*W X)-3/5*(L X*Z X)-5/2*a^2*W X-9/100*Z X) ≤
      ip r (split W Z L) (fun X => L X ^ 2) :=
    avg_mono fun X hx => (split_point (l := L X) (h.range X hx).1 (h.range X hx).2
      (h.marked X hx).1 (h.marked X hx).2 ha).2.2
  have q := h.loss
  unfold mean at *
  simp only [avg_sub,avg_mul_left] at t
  unfold ip dot at *
  linarith only [t,q]

theorem ip_cauchy (r : ℕ) (f g : Row n → ℝ) :
    (ip r f g)^2 ≤ ip r f f * ip r g g := by
  have p := nonneg (space r (Fin n)) f
  rcases p.eq_or_lt with e | e
  · unfold ip
    rw [dot_zero _ f g e.symm,← e]
    norm_num
  let a := ip r f f
  let b := ip r f g
  let h := fun X => a*g X-b*f X
  have q : 0 ≤ ip r h h := nonneg _ _
  have t : ip r h h = a^2 * ip r g g - 2*a*b*ip r f g + b^2 * ip r f f := by
    simp only [ip,dot,← avg_mul_left,← avg_add,← avg_sub]
    refine avg_congr fun X _ => ?_
    unfold h
    ring
  apply le_of_mul_le_mul_left _ (show 0 < ip r f f from e)
  unfold a b at t
  linarith only [t,q]

#print axioms Costs.split_square
#print axioms Costs.split_lower
#print axioms ip_cauchy
end Erdos1020.Slice.Exterior
