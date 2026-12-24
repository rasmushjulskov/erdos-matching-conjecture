import Erdos1020General.RankClaim

/-! The upper payment pays for the loss in moving the cut. Only the local covariance and the two sample costs remain. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

structure Residual (m r : ℕ) (G : Family n) (H : Row n → ℝ) (u : ℝ) : Prop where
  pos : 0 ≤ u
  control : ∃ t, 0 ≤ t ∧
    lo r (n-r)^2*higherLoss m r G H * (excess r G H * (1-excess r G H)) ≤ t^2 ∧
    -excess r G H*avgSlack m r G H+t ≤ xParam m*u

def missCost (d : Plan ℝ) (m r : ℕ) (h v u j : ℝ) :=
  d.nu*h*upperDebit m r*u + j+remR r*h*d.cut v

theorem credit {x b A h p t u w z : ℝ} (p0 : 0 ≤ p) (b0 : 0 < b)
    (x0 : 0 ≤ x) (a0 : 0 ≤ A) (h0 : 0 ≤ h) (u0 : 0 ≤ u) (w0 : 0 ≤ w)
    (h1 : w*h ≤ b) (l : b*(t-z) ≤ w*(p+A*x*u)) :
    h*max 0 (t-z) ≤ p+x*(w*h*(A/b)*u) := by
  apply (mul_le_mul_iff_right₀ b0).mp
  rw [mul_add]
  have e : b*(x*(w*h*(A/b)*u)) = A*x*u*w*h := by field_simp
  rw [e]
  rcases le_total (t-z) 0 with k|k
  · rw [max_eq_left k,mul_zero,mul_zero]
    positivity
  rw [max_eq_right k]
  linarith only [mul_le_mul_of_nonneg_right l h0,mul_le_mul_of_nonneg_right h1 p0]

theorem cost_cover (q : Scene m r M T G H) {d : Plan ℝ} (a : Fits d m r G H)
    {u j : ℝ} (w : Residual m r G H u) (b : Penalty n m r j (d.cut (energy m r G H))) :
    shortfall m r G H (d.cut (energy m r G H)) ≤ paidGap m r G H +
      xParam m*missCost d m r (mean (r-1) H) (energy m r G H) u j := by
  have hr := q.f.hr
  have hm := q.hm
  have hn := q.f.within
  obtain ⟨i,ha⟩ := exists_final (by omega : 0 < n)
  have p := q.o.toPair
  have v0 : 0 ≤ energy m r G H := (nonneg _ _).trans (L_sq q.f G H).le
  have a0 := up_nonneg q.f.hm (by omega : 2 ≤ r)
  have h0 : 0 ≤ mean (r-1) H := (avg_range fun j _ => p.range j).1
  have p0 := mul_nonneg a0 (pay_nonneg q.f q.ls p)
  have x := (x_pos q.f.hm).le
  have nu := a.toValid.nu0
  have e := miss q.f (by omega) ha q.ls p (add_nonneg a.k0 (mul_nonneg nu v0)) b
  obtain ⟨t,t0,ht,et⟩ := w.control
  have z := purchase_label q ha a (add_nonneg p0 (mul_nonneg (mul_nonneg a0 x) w.pos))
    (lag_cost q.f p t0 ht et)
  have h := credit p0 (low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r))
    x a0 h0 w.pos nu a.last z
  dsimp only [Plan.cut] at e h
  unfold missCost paidGap upperDebit Plan.cut
  linarith only [e,h]

#print axioms credit
#print axioms cost_cover
end Erdos1020.Slice.Traces.Low
