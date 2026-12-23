import Erdos1020General.OuterCross

/-! The lower bound on correlation obtained by testing at an exterior success. Keep the two high-degree errors separate. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {f g a d : Row n → ℝ} {Q s C A B ξ : ℝ}

theorem gram_labels (h : Shape n m r) (p : 0 < Q) (g a : Row n → ℝ) :
    linearGram r g a = R r*Q*ip r g (lin (labels r Q a)) := by
  have hn := h.room
  have hr := h.hr
  have v := Rpos hr
  have e : linearGram r g a = ip r (linPart r a) g := by
    rw [← Exterior.gram_eq (by omega) (by omega),linearGram,linearGram,ip,ip,comm]
  rw [e,ip,ip,comm _ g _,← scale]
  refine avg_congr fun X _ => ?_
  dsimp only
  rw [labels_lin,mul_div_cancel₀ _ (mul_pos v p).ne']

theorem bound_scalar {x w b u L D U E z : ℝ} (px : 0 < x) (pw : 0 < w)
    (test : U+x*E ≤ (b+x*s)*u)
    (first : -((x/w)^2*A*B) ≤ U-b*u+x/w*L)
    (second : -((x/w)^2*z*B) ≤ E-Q*u+x/w*D)
    (up : D ≤ C) :
    w*(Q-s)*u ≤ L+x*C+x/w*(A+x*z)*B := by
  have eq :
      L+x*C+x/w*(A+x*z)*B-w*(Q-s)*u =
        w/x*((b+x*s)*u-(U+x*E))+
        w/x*(U-b*u+x/w*L- -((x/w)^2*A*B))+
        w*(E-Q*u+x/w*D- -((x/w)^2*z*B))+x*(C-D) := by
    field_simp
    ring
  rw [← sub_nonneg,eq]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr test))
    (mul_nonneg (by positivity) (sub_nonneg.mpr first))) (mul_nonneg pw.le (sub_nonneg.mpr second)))
    (mul_nonneg px.le (sub_nonneg.mpr up))

theorem bounded_var (h : ∀ X ∈ space r (Fin n), 0 ≤ d X ∧ d X ≤ ξ) :
    cov r d d ≤ (ξ/2)^2 := by
  have t : ip r d d ≤ ξ*mean r d := by
    rw [mean,← avg_mul_left]
    exact avg_mono fun X hx => mul_le_mul_of_nonneg_right (h X hx).2 (h X hx).1
  unfold cov
  nlinarith only [t,sq_nonneg (mean r d-ξ/2)]

theorem signal (h : Shape n m r) (p : 0 < Q) (pa : 0 ≤ A) (pb : 0 ≤ B) (pz : 0 ≤ ξ)
    (eq : mean r d = Q) (u : ip r (rest r a) (rest r a) ≤ A^2) (v : cov r g g ≤ B^2)
    (hd : ∀ X ∈ space r (Fin n), 0 ≤ d X ∧ d X ≤ ξ)
    (test : ip r (K r univ a) g+xParam m*ip r (K r univ d) g ≤ (mean r a+xParam m*s)*mean r g)
    (cross : linearGram r g d ≤ C) :
    omegaR m r*(Q-s)*mean r g ≤ R r*Q*ip r g (lin (labels r Q a))+
      xParam m*C+xParam m/omegaR m r*(A+xParam m*(ξ/2))*B := by
  have hn := h.room
  have hr := h.hr
  have i := K_tail h pa pb u v
  have j := K_tail h (by positivity : 0 ≤ ξ/2) pb
    ((norm_rest (by omega) (by omega) d).trans (bounded_var hd)) v
  rw [K_cross h,gram_labels h p] at i
  rw [K_cross h,eq] at j
  exact bound_scalar (x_pos h.hm) h.pos test i j cross

#print axioms gram_labels
#print axioms bound_scalar
#print axioms bounded_var
#print axioms signal
end Erdos1020.Slice.Traces.Outer
