import Erdos1020General.LayerBound

/-! A covariance test on the direct sum with a prescribed lower bound
on the selected density. Taking that lower bound to be zero gives the
scalar test. A nonzero value is used in the marked moment matrix. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m : ℕ} {a b d l : ℝ} {f g u v : Row n → ℝ}

def cov2 (t : ℕ) (b : ℝ) (f g u v : Row n → ℝ) :=
  dot2 t b f g u v - mean2 t b f g * mean2 t b u v

theorem floor_norm (hn : j ≤ n) (a : ℝ) (f : Row n → ℝ) :
    0 ≤ norm j f - 2*a*mean j f+a^2 := by
  have v := norm_nn j (fun X => f X-a)
  have he : (space j (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  have e : norm j (fun X => f X-a) = norm j f - 2*a*mean j f+a^2 := by
    unfold norm ip dot mean
    rw [← avg_mul_left,← avg_sub,← avg_const he (a^2),← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  exact e ▸ v

theorem var_nn (hn : t ≤ n) (hb : 0 ≤ b) (bb : b ≤ 1) (f g : Row n → ℝ) :
    0 ≤ var2 t b f g := by
  have z := blend_nn hb bb (floor_norm hn (mean2 t b f g) f)
    (floor_norm (by omega : t-1 ≤ n) (mean2 t b f g) g)
  unfold var2 size2 mean2 blend at *
  linarith only [z]

theorem mean_add (t : ℕ) (b a d : ℝ) (f g u v : Row n → ℝ) :
    mean2 t b (fun X => a*f X+d*u X) (fun X => a*g X+d*v X) =
    a*mean2 t b f g+d*mean2 t b u v := by
  simp only [mean2,blend,mean,avg_add,avg_mul_left]
  ring

theorem var_add (t : ℕ) (b a d : ℝ) (f g u v : Row n → ℝ) :
    var2 t b (fun X => a*f X+d*u X) (fun X => a*g X+d*v X) =
    a^2*var2 t b f g + 2*a*d*cov2 t b f g u v + d^2*var2 t b u v := by
  rw [var2,mean_add,size2,combination,combination]
  unfold var2 cov2 size2 dot2 blend
  ring

theorem var_cost (hn : t ≤ n) (hb : 0 ≤ b) (bb : b ≤ 1)
    (hp : 0 < a) (e : var2 t b f g ≤ a) (u v : Row n → ℝ) :
    cov2 t b f g u v ^ 2 ≤ a*var2 t b u v := by
  let c := cov2 t b f g u v
  have x := var_nn hn hb bb (fun X => (-c)*f X+a*u X) (fun X => (-c)*g X+a*v X)
  rw [var_add] at x
  apply le_of_mul_le_mul_left _ hp
  unfold c at x
  linarith only [x,mul_le_mul_of_nonneg_left e (sq_nonneg (cov2 t b f g u v))]

theorem var_cap (p : Probability t f) (q : Probability (t-1) g) (hb : 0 ≤ b) (bb : b ≤ 1)
    (lo : l ≤ mean2 t b f g) : var2 t b f g ≤ mean2 t b f g*(1-l) := by
  have h : size2 t b f g ≤ mean2 t b f g :=
    blend_mono hb bb
      (avg_mono fun X hx => mul_le_of_le_one_right (p X hx).1 (p X hx).2)
      (avg_mono fun Y hy => mul_le_of_le_one_right (q Y hy).1 (q Y hy).2)
  have z : 0 ≤ mean2 t b f g := blend_nn hb bb p.mean_range.1 q.mean_range.1
  unfold var2
  linarith only [h,mul_le_mul_of_nonneg_left lo z]

theorem dot_below (p : Probability t f) (h : ∀ X ∈ space t (Fin n), 0 < f X → a ≤ u X) :
    a * mean t f ≤ ip t f u := by
  rw [mean,← avg_mul_left]
  refine avg_mono fun X hx => ?_
  rcases (p X hx).1.eq_or_lt with z | z
  · rw [← z,mul_zero,zero_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h X hx z) z.le

#print axioms var_cost
#print axioms var_cap
end Erdos1020.Slice.TwoLayer
