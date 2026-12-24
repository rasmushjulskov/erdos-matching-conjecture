import Erdos1020General.PeakFailures
import Erdos1020General.DrawTable

/-! Optimize the two nonnegative weights. Zero failure probabilities and zero residual energy are included. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {S : Row n} {t : ℕ} {u : Fin n → ℝ} {a b d m₀ : ℝ} {U F : Row n → ℝ}

theorem optimize (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s*t*d ≤ (s+t)*s*a + (s+t)*t*b) :
    d ≤ (Real.sqrt a + Real.sqrt b)^2 := by
  let w := d-a-b
  have p := Real.sqrt_nonneg a
  have q := Real.sqrt_nonneg b
  rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  suffices w ≤ 2*Real.sqrt a*Real.sqrt b by unfold w at this; linarith
  by_cases z : w ≤ 0
  · exact z.trans (by positivity)
  have wp := lt_of_not_ge z
  have f (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : s*t*w ≤ s^2*a+t^2*b := by
    unfold w
    linarith only [e s t hs ht]
  rcases hb.eq_or_lt with rfl|bh
  · have l := f w (a+1) wp.le (by positivity)
    nlinarith only [l,sq_pos_of_pos wp]
  have z' : w^2 ≤ 4*a*b := by
    apply le_of_mul_le_mul_left _ bh
    linarith only [f (2*b) w (by positivity) wp.le]
  have v : (2*Real.sqrt a*Real.sqrt b)^2 = 4*a*b := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
    ring
  exact le_of_sq_le_sq (z'.trans_eq v.symm) (by positivity)

theorem cs {α : Type*} (D : Finset α) (f g : α → ℝ) :
    dot D f g ≤ Real.sqrt (dot D f f) * Real.sqrt (dot D g g) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (EMC.Spec.nonneg ..),Real.sq_sqrt (EMC.Spec.nonneg ..)]
  simpa only [dot,sq] using Draw.cauchy D f g

theorem Parents.root (w : Parents t S U H)
    (ht : 1 ≤ t) (h : t < S.card) (z : lin u S = 0)
    (e : ∀ X ∈ layer t S, U X = m₀ + lin u X + F X)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ca : charge S t u * (1-avg (layer (t-1) S) H) ≤ a^2)
    (cb : 9/16 * dot (layer t S) (grad t S F) F ≤ b^2) :
    -dot (layer t S) (grad t S (half (lin u) F)) (neg U) ≤ (a+b)^2 := by
  have o (i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
      i*j*(-dot (layer t S) (grad t S (half (lin u) F)) (neg U)) ≤
        (i+j)*i*a^2 + (i+j)*j*b^2 := by
    rw [mul_neg,← neg_mul]
    exact (w.bound ht h z e hi hj).trans (add_le_add
      (mul_le_mul_of_nonneg_left ca (by positivity)) (mul_le_mul_of_nonneg_left cb (by positivity)))
  simpa only [Real.sqrt_sq ha,Real.sqrt_sq hb] using optimize (sq_nonneg a) (sq_nonneg b) o

theorem add_error {v p f : ℝ} (vp : 0 ≤ v) (hp : 0 ≤ p) (hf : 0 ≤ f)
    (e : v ≤ p^2 + f*Real.sqrt v) : v ≤ (p+f)^2 := by
  have z := Real.sqrt_nonneg v
  have w := Real.sq_sqrt vp
  by_contra! h
  have g : p+f < Real.sqrt v := by
    by_contra! h'
    nlinarith [pow_le_pow_left₀ z h' 2]
  nlinarith only [w,e,mul_nonneg hp hf,mul_pos (sub_pos.mpr g) (show 0 < Real.sqrt v+p by linarith)]

#print axioms optimize
#print axioms Parents.root
#print axioms add_error
end Erdos1020.Slice.Traces.Peak
