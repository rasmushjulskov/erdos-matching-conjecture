import Erdos1020General.SectionFormula
import Erdos1020General.PencilFixed

/-! The parameters in the real proof and the scalar arithmetic program agree. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

open Traces.Pencil Parameters

def actual (n k r : ℕ) : Factors ℝ where
  x := xParam k
  y := 1/(r:ℝ)
  b := lowWeight (k+1) r
  B := lowWeight k r
  R := R r
  d := gap k r
  rho := rate n r
  c := lo r (n-r)
  F := factor k r
  theta := theta k r
  xi := xi k r
  beta := beta k r
  keep := keep n k r
  drop := dropRate n r
  tau := tau k r
  phi := phi k
  zeta := ((lowWeight k r-lowWeight (k+1) r)/rate n r)/lowWeight (k+1) r
  start := eMin (k+1) r + 3/10

theorem R_eq (hr : 3 ≤ r) : R r = 1 - 1/(r:ℝ) := by
  rw [R,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_div,
    div_self (by positivity : (r:ℝ) ≠ 0)]

theorem rate_eq (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    rate n r = xParam k / gap k r := by
  have a : 0 < 1/(k:ℝ) := by positivity
  have d := rate_pos (by omega) (off_size hk (by omega) pop).2.1
  have e : 1/(k:ℝ) / rate n r = gap k r := inverse_rate hk (by omega) pop
  rw [← e,xParam,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ a.ne']

theorem lo_eq (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    lo r (n-r) = xParam k*R r/gap2 k r := by
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [lo,(off_size hk (by omega) pop).1,Nat.sub_sub,show 1+1=2 from rfl,
    mul_comm (xParam k),mul_div_assoc, xParam,← tau_eq hk hr,R,tau,
    div_mul_div_comm,mul_comm _ (r:ℝ),mul_div_mul_left _ _ rp.ne']

theorem rho_ratio (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    rate n r/(1+rate n r) = xParam k/factor k r := by
  have e := (off_size hk (by omega) pop).1
  have big := Nat.mul_le_mul_right r hk
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have t : 0 < (k:ℝ)*r-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k*r))
  have p := rate_pos (by omega) (off_size hk (by omega) pop).2.1
  have t' : 0 < (r:ℝ)*k-1 := by rwa [mul_comm]
  rw [div_eq_div_iff (by positivity) (factor_pos _ _).ne',rate,e,
    Nat.cast_sub (by omega : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one,xParam,factor,R_eq hr]
  field_simp [t.ne', t'.ne']
  ring

theorem actual_eq (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    actual n k r = Factors.params (Traces.Pencil.Calc.form (exactInputs k r)) := by
  have e := left_eq hk hr
  have q : (exactInputs k r).change = (lowWeight k r-lowWeight (k+1) r)/rate n r := by
    subst n
    rfl
  unfold actual
  rw [← e,← q]
  unfold xi beta keep dropRate kept factor theta
  simp only [rate_eq hk hr pop,lo_eq hk hr pop,tau_eq hk hr,R_eq hr]
  rfl

#print axioms R_eq
#print axioms rate_eq
#print axioms lo_eq
#print axioms rho_ratio
#print axioms actual_eq
end
end Erdos1020.Slice.Ordered.Sections
