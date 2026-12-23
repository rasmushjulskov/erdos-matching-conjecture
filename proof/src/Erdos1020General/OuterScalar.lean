import Erdos1020General.OuterNecessary

/-! Scalar consequences on a single rectangle in the two probabilities. Treat both probability bounds as constants throughout the rectangle. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace EndTest

variable {q : Quota ℝ} {w : Values} {P g : ℝ}

def K (q : Quota ℝ) (P : ℝ) := q.eps+q.lam*P
def S (q : Quota ℝ) (P g : ℝ) := q.f*((1-g)-2*q.b*P)

structure Base (q : Quota ℝ) (P g : ℝ) : Prop where
  pos : 0 < P
  price : q.f*g < 1-g
  limit : K q P < 2*q.d0
  curve : K q P ≤ q.d0 ∨ K q P^2*q.f < 4*q.nu*P*(2*(1-g)-q.f*g)

variable (d : Proper q) (e : Base q P g) (h : Possible q P g w)
include d e h

theorem a_pos : 0 < 1-g :=
  lt_of_le_of_lt (mul_nonneg d.f.le h.g0) e.price

omit e in
theorem d_pos : 0 < w.d := (d.eps.trans_lt d.ge).trans_le h.d

omit d in
theorem substitution : P*w.z ≤ K q P-w.d+P*g*w.T := by
  unfold K
  linarith only [h.upper,mul_le_mul_of_nonneg_left h.price e.pos.le]

theorem half_site : q.f*w.z ≤ 2*(1-g)*w.T := by
  have hh := a_pos d e h
  have hp := e.pos
  have pt := h.T
  have pf := d.f
  have u := d_pos d h
  let L := 2*(1-g)-q.f*g
  have pl : 0 < L := by unfold L; linarith only [hh,e.price]
  by_contra! a
  have b : P*L*w.T < q.f*(K q P-w.d) := by
    unfold L
    linarith only [mul_lt_mul_of_pos_left a hp,
      mul_le_mul_of_nonneg_left (substitution e h) pf.le]
  rcases e.curve with k|k
  · have t : 0 < P*L*w.T := by positivity
    linarith only [b,t,mul_le_mul_of_nonneg_left (k.trans h.d) pf.le]
  have z := (mul_le_mul_of_nonneg_left h.height (mul_pos hp pl).le).trans_lt
    (by rw [← mul_assoc,mul_right_comm (P*L)]; exact mul_lt_mul_of_pos_right b u)
  change K q P ^ 2*q.f < 4*q.nu*P*L at k
  linarith only [z,k,mul_nonneg pf.le (sq_nonneg (2*w.d-K q P))]

theorem lower_cubic :
    (1-g)^2*w.T*(1+q.extra)+w.B ≤ 2*q.f*q.b*w.d+q.f*w.z*(1-g) := by
  have a := a_pos d e h
  have v := sub_nonneg.mpr h.mass
  have t := half_site d e h
  have x := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.mass) (sub_nonneg.mpr h.mass)) h.T.le
  have y := mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ a.le h.mass 2))
    h.T.le) d.finite
  linarith only [h.cubic,x,y,mul_le_mul_of_nonneg_left t v]

theorem necessary :
    P*(1-g)*((1-g)*(1+q.extra)-q.f*g)*w.T+S q P g*w.d+q.beta*(w.d-q.eps)/w.T ≤
      q.f*(1-g)*K q P+P*(q.beta*g+q.err) := by
  have j : w.d-q.eps-P*g*w.T ≤ P*w.j := by linarith only [h.upper]
  have p := mul_le_mul_of_nonneg_left (lower_cubic d e h) e.pos.le
  have v := mul_le_mul_of_nonneg_left (substitution e h) (mul_nonneg d.f.le (a_pos d e h).le)
  have m : q.beta*(w.d-q.eps)-P*(q.beta*g+q.err)*w.T ≤ P*w.B*w.T := by
    have m := h.mixed
    rw [sub_le_iff_le_add,div_le_iff₀ h.T] at m
    linarith only [mul_le_mul_of_nonneg_left m e.pos.le,mul_le_mul_of_nonneg_left j d.beta]
  unfold S
  rw [← le_sub_iff_add_le',div_le_iff₀ h.T]
  linarith only [m,mul_le_mul_of_nonneg_right p h.T.le,mul_le_mul_of_nonneg_right v h.T.le]

end EndTest

#print axioms EndTest.half_site
#print axioms EndTest.lower_cubic
#print axioms EndTest.necessary
end Erdos1020.Slice.Traces.Outer
