import Erdos1020General.OuterQuota

/-! Normalize by the positive-part mass and the variance, keeping the finite-rank term from the shared tangent. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment
variable {l : ℕ} {v : Report} {b : Experiment l n}

namespace Calibrated
variable {q : Quota ℝ} {j : Row n → ℝ} {P g : ℝ} {i : Fin n}

theorem prices {d U V p F J e : ℝ} (hd : 0 < d) (hu : 0 < U)
    (test : d^2-e*U*d ≤ p*(V-F+J)) (h : V-F ≤ g*V) (hp : 0 ≤ p)
    (budget : p ≤ P*U) (w : 0 ≤ g*V+J) :
    d/U-e ≤ P*(g*(V/d)+J/d) := by
  field_simp
  linarith only [test,mul_le_mul_of_nonneg_left h hp,mul_le_mul_of_nonneg_right budget w]

theorem third {d V F B K z f p R U t e : ℝ} (hd : 0 < d) (hv : 0 < V)
    (hf : 0 ≤ F) (hz : 0 < z) (ht : 0 < t) (u : 0 < U) (x : U ≤ q.b)
    (r₁ : f ≤ q.f) (r₂ : R ≤ q.f) (fin : e*(t*z) ≤ d)
    (bound : F^2 ≤ d*(K-B)) (price : K ≤ 2*(f*V)*d+(R*z-2*p)*F+t*z*p^2)
    (choose : p = F/(t*z)) (proper : Proper q) :
    (F/V)^2*(V/d)*(1+e)+B/V ≤ 2*q.f*q.b*(d/U)+q.f*z*(F/V) := by
  have add : K+F^2/(t*z) ≤ 2*(f*V)*d+R*z*F := by
    have eq : 2*(f*V)*d+(R*z-2*p)*F+t*z*p^2+F^2/(t*z) = 2*(f*V)*d+R*z*F := by
      rw [choose]
      field_simp
      ring
    linarith only [price,eq]
  have saved : F^2*e ≤ d*(F^2/(t*z)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left fin (sq_nonneg F)]
  have w : F^2*(1+e)+d*B ≤ 2*q.f*V*d^2+q.f*z*F*d := by
    linarith only [saved,bound,mul_le_mul_of_nonneg_left add hd.le,
      mul_le_mul_of_nonneg_right r₁ (by positivity : 0 ≤ V*d^2),
      mul_le_mul_of_nonneg_right r₂ (by positivity : 0 ≤ z*F*d)]
  have pq := proper.f
  field_simp
  linarith only [mul_le_mul_of_nonneg_right w u.le,
    mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ q.f*V*d^2)]

variable (c : Calibrated m r v b q j P g)
include c

theorem floor : q.d0*unit r v ≤ b.value r :=
  c.d.trans ((portion_first c.h c.t).1.trans (portion_first c.h c.t).2)

theorem pos : 0 < b.value r := (mul_pos (c.proper.eps.trans_lt c.proper.ge) c.scale.1).trans_le c.floor

theorem var : 0 < b.V r := (mul_pos c.proper.nu c.scale.1).trans_le c.low

theorem top : ∃ i, 0 < b.a i ∧ ∀ j, b.a j ≤ b.a i := by
  have hn := c.h.shape.room
  have hr := c.h.shape.hr
  have ne : (univ : Row n).Nonempty := by
    rw [← card_pos,card_univ,Fintype.card_fin]; omega
  obtain ⟨i,_,u⟩ := exists_max_image univ b.a ne
  refine ⟨i,?_,fun j => u j (mem_univ _)⟩
  by_contra! h
  have z : ∀ j ∈ (univ : Row n), b.a j = 0 :=
    (sum_eq_zero_iff_of_nonpos (fun j hj => (u j hj).trans h)).mp c.h.zero
  have y : b.V r = 0 := by
    rw [V,variance,sum_eq_zero (fun j hj => by rw [z j hj];norm_num),mul_zero]
  exact c.var.ne' y

theorem positive : 0 ≤ b.first r := by
  have u := mul_le_of_le_one_left c.var.le c.probs.2.2.2
  linarith only [c.first,u]

theorem reduce (hi : 0 < b.a i) (cap : ∀ j, b.a j ≤ b.a i) :
    (b.first r/b.V r)^2*(b.V r/b.value r)*(1+q.extra)+b.mixed r/b.V r ≤
      2*q.f*q.b*(b.value r/unit r v)+q.f*b.a i*(b.first r/b.V r) := by
  have hr := c.h.shape.hr
  have t : (0:ℝ) < ((r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  have f := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (c.label i) t.le)
    c.proper.finite).trans (c.finite.trans c.floor)
  exact third c.pos c.var c.positive hi t c.scale.1 c.scale.2 c.rank c.size f
    (positive_price b r) (part_cubic c.h hi cap _) rfl c.proper

end Calibrated

end Experiment

#print axioms Experiment.Calibrated.prices
#print axioms Experiment.Calibrated.third
#print axioms Experiment.Calibrated.top
#print axioms Experiment.Calibrated.positive
#print axioms Experiment.Calibrated.reduce
end Erdos1020.Slice.Traces.Outer
