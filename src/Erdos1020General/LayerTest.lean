import Erdos1020General.LayerCov

/-! The squared selector inequality, valid with any lower endpoint
l of the window in the exterior mass. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n t m : ℕ} {a b d l : ℝ} {f g u v : Row n → ℝ}

def Swing (m : ℕ) (b p x y : ℝ) :=
  ∀ l : ℝ, l < 1 → l ≤ p → drift m*x ≤ m*b →
    p*(m*b-drift m*x)^2 ≤ (1-l)*allowance m^2*(y-x^2)

theorem Size.test (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (f g : Row n → ℝ)
    (hu : Probability (t+1) u) (hv : Probability t v) (pos : 0 < mean2 (t+1) b u v)
    (h0 : ∀ X ∈ space (t+1) (Fin n), 0 < u X → m*b ≤ top m t b f g X)
    (h1 : ∀ X ∈ space t (Fin n), 0 < v X → m*b ≤ bottom m t b f g X) :
    Swing m b (mean2 (t+1) b u v) (mean2 t b f g) (size2 t b f g) := by
  intro l lt hl below
  have b0 : 0 ≤ b := by linarith
  have h := s.room
  let p := mean2 (t+1) b u v
  let w := top m t b f g
  let z := bottom m t b f g
  let x := mean2 t b f g
  have lo : (m:ℝ)*b*p ≤ dot2 (t+1) b u v w z := by
    have d := blend_mono b0 bb (dot_below hu h0) (dot_below hv h1)
    unfold p mean2 dot2 w z
    rw [Nat.add_sub_cancel]
    unfold blend at *
    linarith only [d]
  have low : 0 ≤ p*(m*b-drift m*x) := mul_nonneg pos.le (sub_nonneg.mpr below)
  have pay : p*(m*b-drift m*x) ≤ cov2 (t+1) b u v w z := by
    rw [cov2]
    have eq : mean2 (t+1) b w z = drift m*x := s.out_mean b f g
    rw [eq]
    change _ ≤ _ - p*_
    linarith only [lo]
  have a : 0 < p*(1-l) := mul_pos pos (sub_pos.mpr lt)
  have var := var_cap hu hv b0 bb hl
  have c := var_cost (by omega : t+1 ≤ n) b0 bb a var w z
  have e := (pow_le_pow_left₀ low pay 2).trans
    (c.trans (mul_le_mul_of_nonneg_left (s.operator hb bb two f g) a.le))
  rw [var2] at e
  apply le_of_mul_le_mul_left _ pos
  unfold p x at e
  linarith only [e]

theorem Swing.zero (h : Swing m b a d l) (pos : 0 ≤ a)
    (below : drift m*d ≤ m*b) :
    a*(m*b-drift m*d)^2 ≤ allowance m^2*(l-d^2) := by
  simpa only [sub_zero,one_mul] using h 0 zero_lt_one pos below

#print axioms Size.test
#print axioms Swing.zero
end Erdos1020.Slice.TwoLayer
