import Erdos1020General.OuterCorrection
import Erdos1020General.ExteriorSplit

/-! Pairing the disjoint test with a second function. Only the degrees at least two incur the squared rate. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {f g : Row n → ℝ} {a b : ℝ}

theorem ip_center (hn : r ≤ n) (f g : Row n → ℝ) (h : mean r f = 0) :
    (ip r f g)^2 ≤ ip r f f * cov r g g := by
  let u := fun X => g X-mean r g
  have v : ip r f u = ip r f g := by
    unfold ip dot u
    rw [show (fun X => f X*(g X-mean r g)) = fun X => f X*g X - f X*mean r g by
      funext; ring,avg_sub,avg_mul_right,show avg (space r (Fin n)) f = 0 from h,zero_mul,sub_zero]
  have z : ip r u u = cov r g g := by
    simpa only [u,ip,dot,← sq] using centered_square hn g
  rw [← z,← v]
  exact Exterior.ip_cauchy _ _ _

theorem ip_low (hn : r ≤ n) (h : mean r f = 0) (p : 0 ≤ a) (q : 0 ≤ b)
    (u : ip r f f ≤ a^2) (v : cov r g g ≤ b^2) : -(a*b) ≤ ip r f g := by
  have z : (ip r f g)^2 ≤ (a*b)^2 := by
    rw [mul_pow]
    exact (ip_center hn f g h).trans ((mul_le_mul_of_nonneg_left v (nonneg _ _)).trans
      (mul_le_mul_of_nonneg_right u (sq_nonneg _)))
  exact (abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs]) (mul_nonneg p q))).1

theorem norm_rest (hr : 1 ≤ r) (hn : r < n) (g : Row n → ℝ) :
    ip r (rest r g) (rest r g) ≤ cov r g g := by
  rw [rest_pair hr (by simpa)]
  exact sub_le_self _ (nonneg _ _)

theorem K_tail (h : Shape n m r) (p : 0 ≤ a) (q : 0 ≤ b)
    (u : ip r (rest r f) (rest r f) ≤ a^2) (v : cov r g g ≤ b^2) :
    -((xParam m/omegaR m r)^2*a*b) ≤ ip r (K r univ (rest r f)) g := by
  have hr := h.hr
  have hn := h.room
  have hp : (univ : Row n).card = n := by simp
  have room : r+r ≤ (univ : Row n).card := by omega
  have hv := van_rest (by omega : 0 < r) (by rw [Fintype.card_fin];omega) f
  have z : mean r (K r univ (rest r f)) = 0 := (avg_disj_marginal _ _ _ room _).trans
    (hv.mean (by decide))
  refine ip_low (by omega) z (mul_nonneg (sq_nonneg _) p) q ?_ v
  have y := cross_bound room 2 (rest r f) hv
  rw [hp] at y
  have j := factor_falls (by omega : r+r ≤ n) 1
  rw [show Slice.factor n r r 1 = (xParam m/omegaR m r)^2 by rw [Slice.factor,h.rr,sq]] at j
  rw [mul_pow,sq ((xParam m/omegaR m r)^2)]
  exact y.trans (mul_le_mul j u (nonneg _ _) (mul_self_nonneg _))

theorem K_cross (h : Shape n m r) (f g : Row n → ℝ) :
    ip r (K r univ (rest r f)) g =
    ip r (K r univ f) g-mean r f*mean r g+xParam m/omegaR m r*linearGram r g f := by
  have hn := h.room
  have hr := h.hr
  have a : ∀ X ∈ space r (Fin n),
      K r univ (rest r f) X = K r univ f X-mean r f+(xParam m/omegaR m r)*linPart r f X := by
    intro X hx
    have z : (univ \ X).card = n-r := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_powersetCard.mp hx).2]
    have t : r ≤ (univ \ X).card := by omega
    unfold K rest linPart
    rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr t),restricted_lin _ t,z,← ratio_one,
      h.rr,lin,sum_outside,sum_coeff,zero_sub,lin]
    ring
  have e : linearGram r g f = ip r (linPart r f) g := by
    rw [← Exterior.gram_eq (by omega) (by omega),linearGram,linearGram,ip,ip,comm]
  rw [e,ip,ip,ip,← scale,← show dot (space r (Fin n)) (fun _ => mean r f) g =
      mean r f*mean r g from avg_mul_left _ _ _,← Spec.sub,← Spec.add]
  exact avg_congr fun X hx => congrArg (· * g X) (a X hx)

#print axioms ip_center
#print axioms ip_low
#print axioms norm_rest
#print axioms K_tail
#print axioms K_cross
end Erdos1020.Slice.Traces.Outer
