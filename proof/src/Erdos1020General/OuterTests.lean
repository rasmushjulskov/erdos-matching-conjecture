import Erdos1020General.OuterBalance

/-! Cauchy on singleton failures controls the negative part. Cauchy with the positive part as weight retains the mixed moment. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment
variable {l : ℕ} {v : Report} {b : Experiment l n}

variable {f g t : Fin l → Row n → ℝ}

theorem weight_test (hf : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), 0 ≤ f i X)
    (ht : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), 0 ≤ t i X)
    (eq : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), g i X^2 ≤ f i X*t i X) :
    (b.ev r g)^2 ≤ b.ev r f*b.ev r t := by
  let u := fun i X => Real.sqrt (f i X)
  let w := fun i X => Real.sqrt (t i X)
  have a : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), |g i X| ≤ u i X*w i X := by
    intro i hi X hx
    dsimp only [u,w]
    rw [← Real.sqrt_mul (hf i hi X hx),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (eq i hi X hx)
  have z : |b.ev r g| ≤ b.ev r (fun i X => u i X*w i X) := by
    rw [abs_le,neg_le]
    constructor
    · rw [← ev_neg]
      exact ev_mono fun i hi X hx => (neg_le_abs _).trans (a i hi X hx)
    exact ev_mono fun i hi X hx => (le_abs_self _).trans (a i hi X hx)
  have e := b.ev_sq r u w
  rw [ev_congr (f := fun i X => u i X^2) (fun i hi X hx => Real.sq_sqrt (hf i hi X hx)),
    ev_congr (f := fun i X => w i X^2) (fun i hi X hx => Real.sq_sqrt (ht i hi X hx))] at e
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) z 2).trans e

theorem upper_price (h : Observed m r v b) :
    b.value r^2 - 2*b.ev r (fun i X => posPart (b.Z i X))*b.value r ≤
      v.p*(b.V r-b.first r+b.paid r) := by
  let g := fun i X => b.U i X*b.minus i X
  have t := weight_test (g := g) (f := b.U) (t := fun i X => b.minus i X^2)
    (fun i hi X hx => (h.success.top i hi X hx).1) (fun _ _ _ _ => sq_nonneg _) (by
      intro i hi X hx
      dsimp only [g]
      rw [mul_pow]
      have p := h.success.top i hi X hx
      exact mul_le_mul_of_nonneg_right (sq_le p.1 p.2) (sq_nonneg _))
  have e : b.ev r b.U = v.p := h.success.p
  rw [e,minus_sq h] at t
  have u : b.ev r b.minus ≤ b.ev r (fun i X => g i X+posPart (b.Z i X)) := by
    refine ev_mono fun i hi X hx => ?_
    have q := h.success.top i hi X hx
    rcases q.2.eq_or_lt with k|k
    · dsimp only [g]
      rw [k,one_mul]
      exact le_add_of_nonneg_right (le_max_right _ _)
    have j := h.success.test i hi X hx k
    unfold Accepted at j
    refine le_add_of_nonneg_of_le (mul_nonneg q.1 (b.minus_nn i X)) ?_
    exact max_le_max (by linarith only [j]) le_rfl
  rw [value_minus h,ev_add] at u
  have z : 0 ≤ b.value r := ev_nn fun _ _ _ _ => b.plus_nn _ _
  linarith only [t,mul_le_mul_of_nonneg_right u z,sq_nonneg (b.value r-b.ev r g)]

theorem positive_price (b : Experiment l n) (r : ℕ) :
    b.first r^2 ≤ b.value r*(b.skew r-b.mixed r) := by
  have y : b.skew r-b.mixed r = b.ev r (fun i X => lin b.a X^2*b.plus i X) := by
    rw [skew,mixed,← ev_sub]
    refine ev_congr fun i _ X _ => ?_
    have t := congrArg (· * (lin b.a X*b.plus i X)) (b.decomposition i X)
    linarith only [t,congrArg (lin b.a X * ·) (b.product_zero i X)]
  rw [y,first,value]
  exact weight_test (fun i _ X _ => b.plus_nn i X)
    (fun i _ X _ => mul_nonneg (sq_nonneg _) (b.plus_nn i X)) (fun _ _ _ _ => by ring_nf;exact le_rfl)

theorem part_cubic (h : Observed m r v b) {z : ℝ} (pos : 0 < z) (cap : ∀ j, b.a j ≤ z)
    (p : ℝ) :
    b.skew r ≤ 2*(inflation n (r-1)*b.V r)*b.value r+
      (Clip.ell n (r-1)*z-2*p)*b.first r+((r-1:ℕ):ℝ)*z*p^2 := cubic_marks h pos cap p

end Experiment

#print axioms Experiment.weight_test
#print axioms Experiment.upper_price
#print axioms Experiment.positive_price
#print axioms Experiment.part_cubic
end Erdos1020.Slice.Traces.Outer
