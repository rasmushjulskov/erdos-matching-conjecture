import Erdos1020General.OuterDerive

/-! The two errors in the lower bound on correlation pair a function without
linear part with the exterior indicator. So only the part of the indicator
without linear part contributes. A large correlation makes that part small. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {f g a d : Row n → ℝ} {Q s C A B ξ D : ℝ}

theorem drop_linear (hf : Van univ r 2 f) (g : Row n → ℝ) :
    ip r f (rest r g) = ip r f g := by
  have x := hf.mean (by decide)
  have y := (hf.lin_mul (coeff r g)).mean (by decide)
  unfold ip dot rest linPart
  rw [show (fun X => f X*(g X-mean r g-lin (coeff r g) X)) =
    fun X => f X*g X-f X*mean r g-f X*lin (coeff r g) X by funext; ring,
    avg_sub,avg_sub,avg_mul_right]
  simp only [space] at x y ⊢
  rw [x,y,zero_mul,sub_zero,sub_zero]

theorem tail_rest (h : Shape n m r) (p : 0 ≤ A) (q : 0 ≤ B)
    (u : ip r (rest r f) (rest r f) ≤ A^2) (v : ip r (rest r g) (rest r g) ≤ B^2) :
    -((xParam m/omegaR m r)^2*A*B) ≤ ip r (K r univ (rest r f)) g := by
  have hr := h.hr
  have hn := h.room
  have hp : (univ : Row n).card = n := by simp
  have w := (van_rest (by omega : 0 < r) (by rw [Fintype.card_fin]; omega) f).applyK
    (l := r) (by omega)
  have e := K_tail (g := rest r g) h p q u (by
    rw [cov,mean,(van_rest (by omega : 0 < r) (by rw [Fintype.card_fin]; omega) g).mean
      (by decide),zero_mul,sub_zero]
    exact v)
  rwa [drop_linear w] at e

/-- Cauchy's inequality for the linear part of the indicator. -/
theorem linear_floor {b : Fin n → ℝ} (h : Shape n m r) (zero : ∑ i, b i = 0) (g : Row n → ℝ) :
    R r*(ip r g (lin b))^2 ≤ linearGram r g g*variance (r-1) b := by
  have hr := h.hr
  have hn := h.room
  have q := Rpos h.hr
  have w := van_rest (by omega : 0 < r) (by rw [Fintype.card_fin]; omega) g
  have e : ip r g (lin b) = ip r (linPart r g) (lin b) := by
    have y := (w.lin_mul b).mean (by decide)
    have z : avg (space r (Fin n)) (lin b) = 0 :=
      avg_lin (by rw [Fintype.card_fin]; omega) zero
    unfold rest at y
    simp only [sub_mul,avg_sub,avg_mul_left] at y
    simp only [space] at z
    rw [z,mul_zero,sub_zero] at y
    exact sub_eq_zero.mp y
  have c := Exterior.ip_cauchy r (linPart r g) (lin b)
  have s : ip r (lin b) (lin b) = variance r b := by
    rw [variance_eq (by omega) (by omega) zero,ip,dot]
    simp only [mean,sq]
  rw [← e,s] at c
  have v : 0 ≤ variance (r-1) b := variance_pos (by omega) (by omega) b
  have j := mul_le_mul_of_nonneg_left c (sq_nonneg (R r))
  rw [mul_left_comm,scale_variance h] at j
  apply le_of_mul_le_mul_left _ q
  have k := mul_le_mul_of_nonneg_right h.le_R (mul_nonneg (show 0 ≤ linearGram r g g from
    nonneg _ _) v)
  change _ ≤ linearGram r g g*(omegaR m r*variance (r-1) b) at j
  linarith only [j,k]

theorem rest_cap {b : Fin n → ℝ} (h : Shape n m r) (hg : Probability r g) (zero : ∑ i, b i = 0)
    (d : D ≤ 0 ∨ 0 < variance (r-1) b ∧ D*variance (r-1) b ≤ R r*(ip r g (lin b))^2)
    (v : mean r g*(1-mean r g)-D ≤ B^2) : ip r (rest r g) (rest r g) ≤ B^2 := by
  have hr := h.hr
  have hn := h.room
  rw [rest_pair (by omega) (by rw [Fintype.card_fin]; omega)]
  have p : 0 ≤ linearGram r g g := nonneg _ _
  have u : D ≤ linearGram r g g := by
    rcases d with d|⟨x,y⟩
    · exact d.trans p
    exact le_of_mul_le_mul_right (y.trans (linear_floor h zero g)) x
  linarith only [u,v,hg.variance_bound]

theorem sharp_signal (h : Shape n m r) (p : 0 < Q) (pa : 0 ≤ A) (pb : 0 ≤ B) (pz : 0 ≤ ξ)
    (eq : mean r d = Q) (u : ip r (rest r a) (rest r a) ≤ A^2)
    (v : ip r (rest r g) (rest r g) ≤ B^2)
    (hd : ∀ X ∈ space r (Fin n), 0 ≤ d X ∧ d X ≤ ξ)
    (test : ip r (K r univ a) g+xParam m*ip r (K r univ d) g ≤ (mean r a+xParam m*s)*mean r g)
    (cross : linearGram r g d ≤ C) :
    omegaR m r*(Q-s)*mean r g ≤ R r*Q*ip r g (lin (labels r Q a))+
      xParam m*C+xParam m/omegaR m r*(A+xParam m*(ξ/2))*B := by
  have hn := h.room
  have hr := h.hr
  have i := tail_rest h pa pb u v
  have j := tail_rest h (by positivity : 0 ≤ ξ/2) pb
    ((norm_rest (by omega) (by omega) d).trans (bounded_var hd)) v
  rw [K_cross h,gram_labels h p] at i
  rw [K_cross h,eq] at j
  exact bound_scalar (x_pos h.hm) h.pos test i j cross

#print axioms drop_linear
#print axioms tail_rest
#print axioms linear_floor
#print axioms rest_cap
#print axioms sharp_signal
end Erdos1020.Slice.Traces.Outer.Test.Mid
