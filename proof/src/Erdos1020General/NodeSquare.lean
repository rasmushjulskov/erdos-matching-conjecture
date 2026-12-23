import Erdos1020General.NodeDistance

/-! Split by the sign of the mixed term, with one rational quadratic price for both cases. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

private theorem low_charge {P J T Z : ℝ} (t : 0 ≤ T) (j : 0 < J) (a : T ≤ Z*J)
    (u : 0 ≤ P) (h : P ≤ 3*T) :
    (P-3*T)^2/(4*J) ≤ 9*T*Z/4 := by
  rw [div_le_iff₀ (by positivity : 0 < 4*J)]
  linarith only [mul_nonneg u (sub_nonneg.mpr h),mul_nonneg u t,mul_le_mul_of_nonneg_left a t]

private theorem high_charge {P J T U K : ℝ} (t : 0 ≤ T) (j : 0 < J)
    (a : P ≤ T+U*J) (u : U*P ≤ 2*K) (h : 3*T ≤ P) :
    (P-3*T)^2/(4*J) ≤ K/2 := by
  rw [div_le_iff₀ (by positivity : 0 < 4*J)]
  have l := mul_le_mul_of_nonneg_left a ((mul_nonneg (by norm_num : (0:ℝ) ≤ 3) t).trans h)
  linarith only [l,mul_le_mul_of_nonneg_right u j.le,mul_le_mul_of_nonneg_left h t,sq_nonneg T]

def charge (n : ℕ) (z q : ℝ) :=
  (p.P n z q-3*p.T n z)^2/(4*p.J n z q)

variable {q γ : ℝ}

theorem low_case (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q)
    (v : 0 ≤ u) (g : 0 ≤ γ) (cut : q ≤ u+γ*z) (t : p.P n z q ≤ 3*p.T n z) :
    p.charge n z q - 2*q*p.T n z ≤
      (9*p.a+(9+γ)*(p.a+p.C)+u)*p.T n 0/4 := by
  have f := low_charge (p.Tpos n h).le (p.jp' n h e) (p.J_ge n h e) (p.P_pos n h e).le t
  have y := mul_le_mul_of_nonneg_right cut (p.Tpos n h).le
  have a := mul_le_mul_of_nonneg_left (p.zT n h) (by linarith only [g] : 0 ≤ 9+γ)
  have w := mul_le_mul_of_nonneg_left (p.T_max n h) (by linarith only [p.ap,v] : 0 ≤ 9*p.a+u)
  unfold charge
  linarith only [f,y,a,w]

theorem high_case (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) (t : 3*p.T n z ≤ p.P n z q) :
    p.charge n z q - 2*q*p.T n z ≤ p.kl n 0/2+2*(p.a+p.C)*p.T n 0 := by
  have f := high_charge (p.Tpos n h).le (p.jp' n h e) (p.P_le n h e) (p.away n h e) t
  unfold charge
  linarith only [f,p.zT n h,mul_nonneg e (p.Tpos n h).le]

theorem bounded (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q)
    (cl : |c| ≤ b) (v : 0 ≤ u) (g : 0 ≤ γ) (cut : q ≤ u+γ*z) :
    p.charge n z q+(p.A n z+p.κ*p.T n z-p.beta n z-(2*q+c)*p.T n z) ≤ p.K n b u γ := by
  have l := mul_le_mul (le_max_left p.κ 0) (p.T_max n h) (p.Tpos n h).le (le_max_right _ _)
  have a := mul_le_mul ((neg_le_abs c).trans cl) (p.T_max n h) (p.Tpos n h).le
    ((abs_nonneg c).trans cl)
  have s := p.right_error n h
  unfold K
  rcases le_total (p.P n z q) (3*p.T n z) with t|t
  · apply le_trans _ (add_le_add_right (le_max_left _ _) _)
    linarith only [l,a,s,p.low_case n h e v g cut t]
  · apply le_trans _ (add_le_add_right (le_max_right _ _) _)
    linarith only [l,a,s,p.high_case n h e t]

end Data

#print axioms Data.low_case
#print axioms Data.high_case
#print axioms Data.bounded
end Erdos1020.Slice.Traces.Peak.Nodes
