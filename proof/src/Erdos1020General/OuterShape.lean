import Erdos1020General.OuterCutPSD

/-! A common normalization for the two exterior slice sizes. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

structure Shape (n m r : ℕ) : Prop where
  hm : 2 ≤ m
  hr : 3 ≤ r
  size : n = (m+1)*(r-1)

def omegaR (m r : ℕ) := R r-xParam m/r

theorem shape (p : Frame m r M T) : Shape T.card m r := ⟨p.hm,p.hr,p.pop⟩

namespace Shape

variable (h : Shape n m r)
include h

theorem room : 2*r ≤ n := by
  have a := Nat.mul_le_mul_right (r-1) (show 3 ≤ m+1 by have := h.hm; omega)
  have := h.hr
  rw [h.size]
  omega

theorem raw : (n:ℝ) = ((m:ℝ)+1)*(r-1) := by
  have := h.hr
  rw [h.size,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]

theorem xhigh : xParam m ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h.hm)

theorem low : 1/2 ≤ omegaR m r := by
  have hr := h.hr
  have a : xParam m/r ≤ 1/6 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [h.xhigh,show (3:ℝ) ≤ r by exact_mod_cast hr])
  rw [omegaR,R]
  linarith only [a,denom hr]

theorem pos : 0 < omegaR m r := lt_of_lt_of_le (by norm_num) h.low

theorem le_R : omegaR m r ≤ R r := sub_le_self _ (div_nonneg (x_pos h.hm).le (by positivity))

theorem high : omegaR m r ≤ 1 := h.le_R.trans (sub_le_self _ (by positivity : 0 ≤ 1/(r:ℝ)))

theorem rr : Spec.ratio r (n-r) 1 = xParam m/omegaR m r := by
  have hm := h.hm
  have hr := h.hr
  have hn := h.room
  have q : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast (show r < n by omega))
  rw [ratio_one,Nat.cast_sub (by omega : r ≤ n),div_eq_div_iff q.ne' h.pos.ne',h.raw,omegaR,xParam,R]
  field_simp
  ring

theorem rt : Spec.ratio r (n-(r-1)) 1 = xParam m/R r := by
  have hm := h.hm
  have hr := h.hr
  have hn := h.room
  have q : 0 < (n:ℝ)-((r-1:ℕ):ℝ) := sub_pos.mpr (by exact_mod_cast (show r-1 < n by omega))
  rw [ratio_one,Nat.cast_sub (by omega : r-1 ≤ n),div_eq_div_iff q.ne' (Rpos hr).ne',h.raw,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,xParam,R]
  field_simp
  ring

theorem tr : Spec.ratio (r-1) (n-r) 1 = R r*(xParam m/omegaR m r) := by
  have hr := h.hr
  have hn := h.room
  rw [← h.rr,ratio_one,ratio_one,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,R]
  field_simp

theorem factor_one : Slice.factor n r (r-1) 1 = (xParam m)^2/omegaR m r := by
  have u := Rpos h.hr
  rw [Slice.factor,h.rt,h.tr]
  field_simp

theorem small : Slice.factor n r (r-1) 1 ≤ 1/2 := by
  rw [h.factor_one,div_le_iff₀ h.pos]
  nlinarith only [h.low,h.xhigh,x_pos h.hm]

theorem linear_scale : R r^2*kap n r = omegaR m r*kap n ((r-1:ℕ):ℝ) := by
  have hm := h.hm
  have hr := h.hr
  have hn := h.room
  have z : 1 < n := by omega
  have e : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast z)
  rw [kap,kap,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,omegaR,R,xParam]
  field_simp
  rw [h.raw]
  ring

end Shape

#print axioms Shape.room
#print axioms Shape.rr
#print axioms Shape.rt
#print axioms Shape.factor_one
#print axioms Shape.small
#print axioms Shape.linear_scale
end Erdos1020.Slice.Traces.Outer
