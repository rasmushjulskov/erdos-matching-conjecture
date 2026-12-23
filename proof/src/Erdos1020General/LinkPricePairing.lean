import Erdos1020General.OuterShadow

/-! Pairing the two error terms against probabilities. The slope has
mean at most p and pairs with a centred function. The retained drop
is controlled by its mean alone. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces
variable {α : Type*} {D : Finset α} {u w : α → ℝ} {a s p c : ℝ}

theorem variance_price {z p : ℝ} (hz : 0 ≤ z) (hp : z ≤ p) (h1 : p ≤ 1) :
    z*(1-z) ≤ p*(1-p/2)^2 := by
  rcases le_total p (1/2) with h|h
  · have e := mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1-p-z by linarith)
    linarith only [e,mul_nonneg (hz.trans hp) (sq_nonneg p)]
  have l : 0 ≤ 3*p-p^2-1 := by
    linarith only [mul_nonneg (hz.trans hp) (sub_nonneg.mpr h1),h]
  linarith only [sq_nonneg (z-1/2),mul_nonneg l (sub_nonneg.mpr h1)]

theorem pair_square (D : Finset α) (u w : α → ℝ) :
    (dot D u w)^2 ≤ dot D u u * dot D w w := by
  simpa only [dot,← sq] using Outer.cauchy D u w

theorem pair_lower (hz : 0 ≤ s) (h : dot D u u*dot D w w ≤ s^2) :
    -s ≤ dot D u w := by
  rw [neg_le]
  apply le_of_sq_le_sq _ hz
  rw [neg_sq]
  exact (pair_square ..).trans h

theorem centered_pair (ne : D.Nonempty) (z : avg D u = 0)
    (hu : dot D u u ≤ a^2) (ha : 0 ≤ a)
    (hw : ∀ i ∈ D, 0 ≤ w i ∧ w i ≤ 1) (e : avg D w ≤ p) (h : p ≤ 1) :
    -(a*Real.sqrt p*(1-p/2)) ≤ dot D u w := by
  have v := avg_range hw
  have b := (Outer.upper_var ne hw).trans (variance_price v.1 e h)
  let t := fun i => w i-avg D w
  have q : dot D u w = dot D u t := by
    dsimp only [t,dot]
    simp only [mul_sub,avg_sub,avg_mul_right,z,zero_mul,sub_zero]
  have sq : dot D t t ≤ p*(1-p/2)^2 := by simpa only [dot,t,← sq] using b
  rw [q]
  apply pair_lower (mul_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (by linarith))
  rw [mul_pow,mul_pow,Real.sq_sqrt (v.1.trans e),mul_assoc]
  exact mul_le_mul hu sq (EMC.Spec.nonneg ..) (sq_nonneg _)

theorem drop_pair (hu : dot D u u ≤ c) (hs : 0 ≤ s)
    (hw : ∀ i ∈ D, 0 ≤ w i ∧ w i ≤ 1) (e : avg D w ≤ p*s^2) :
    -(s*Real.sqrt (p*c)) ≤ dot D u w := by
  have t : dot D w w ≤ avg D w :=
    avg_mono fun i hi => mul_le_of_le_one_right (hw i hi).1 (hw i hi).2
  have cc := (EMC.Spec.nonneg ..).trans hu
  apply pair_lower (mul_nonneg hs (Real.sqrt_nonneg _))
  apply (mul_le_mul hu (t.trans e) (EMC.Spec.nonneg ..) cc).trans
  rw [mul_pow,← mul_assoc,mul_comm (c*p),mul_comm c p]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total 0 (p*c) with h|h
  · exact (Real.sq_sqrt h).ge
  exact h.trans (sq_nonneg _)

#print axioms centered_pair
#print axioms drop_pair
end Erdos1020.Slice.LinkPrice
