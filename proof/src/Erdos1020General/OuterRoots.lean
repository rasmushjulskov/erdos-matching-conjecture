import Erdos1020General.OuterPulse

/-! Normalize the two root estimates by the same mass, then bound the leading and correction terms of the signal. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

namespace Boxed
variable {i l : ℕ} {d : Rank ℝ} {b : Slab ℝ} {w : Rates ℝ} {v : Report}
  {a : Experiment l n} {q : Quota ℝ} {y : Root ℝ} (p : Boxed i m r d b w v)
include p

variable {u G g : ℝ}

theorem residual (h : Pulse d w u G g) (f : u*(R r*v.w) ≤ a.V r) :
    v.E-omegaR m r*v.Q^2*a.V r ≤ G^2*v.w := by
  have t := mul_le_mul p.z.om (pow_le_pow_left₀ p.t.q.le p.floor 2)
    (sq_nonneg _) p.z.o.le
  have z := mul_nonneg p.z.e.om.le (sq_nonneg w.q)
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left p.z.lower z) h.v) p.W.le
  have g' := mul_le_mul t f (mul_nonneg h.v p.nw.le)
    (mul_nonneg p.z.o.le (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right h.res p.W.le,p.energy,k,g']

theorem sqrt : 0 < Real.sqrt v.w := Real.sqrt_pos.mpr p.W

theorem upper_sqrt : w.A ≤ Real.sqrt v.w := by
  have e := p.t.AL.trans p.f.1
  nlinarith only [e,Real.sq_sqrt p.W.le,p.sqrt]

theorem rootB : v.u*(1-v.u) ≤ (w.B*v.u/Real.sqrt v.w)^2 := by
  rw [div_pow, Real.sq_sqrt p.W.le,le_div_iff₀ p.W,mul_pow]
  have a : 1-v.u ≤ w.B^2 := (sub_le_sub_left (p.f.1.trans p.h.mean.1) _).trans p.t.BL
  have e := mul_le_mul a p.h.mean.1 p.W.le (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left e p.U.le]

theorem main_signal :
    d.om/d.R*(1-1/96*w.sb/w.q) ≤ omegaR m r/R r*(1-v.bar/v.Q) := by
  have f := fraction p.barred (mul_nonneg (by norm_num) p.t.sb) p.t.q p.floor
  exact mul_le_mul p.z.omR (sub_le_sub_left f _)
    (sub_nonneg.mpr ((div_le_one p.t.q).mpr p.t.qs)) (div_nonneg p.z.o.le p.z.R0.le)

theorem one_signal :
    v.unit m r ≤ d.xi*w.M/(4*d.T₀)*v.u := by
  apply p.cap.trans
  rw [← mul_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left p.h.mean.1
    (div_nonneg (mul_nonneg p.z.p.xi.le p.t.M) (mul_nonneg (by norm_num) p.z.p.T₀.le))

theorem correction :
    xParam m*xi m r/(2*Real.sqrt v.w) ≤ 1/96*d.xi/(2*w.A) := by
  have h := p.z.xi_bounds.2
  have i : 0 < xi m r := by
    rw [xi_eq p.z.hm' p.z.hr]
    exact add_pos zero_lt_one (div_pos (sub_pos.mpr p.z.fhi) p.z.rp)
  exact fraction (mul_le_mul p.z.xmax h i.le (by norm_num)) (mul_nonneg (by norm_num) p.z.p.xi.le)
    (mul_pos (by norm_num) p.t.A) (mul_le_mul_of_nonneg_left p.upper_sqrt (by norm_num))

theorem second_signal (pos : 0 < G) :
    1/omegaR m r*(G*Real.sqrt v.w+xParam m*(xi m r/2))*(w.B*v.u/Real.sqrt v.w) ≤
      w.B*(G+1/96*d.xi/(2*w.A))/d.om*v.u := by
  have u := add_le_add (le_refl G) p.correction
  have h := p.z.p.xi
  have e := p.t.A
  have t := fraction (mul_le_mul_of_nonneg_left u p.t.B)
    (mul_nonneg p.t.B (by positivity)) p.z.e.om p.z.om
  apply le_trans _ (mul_le_mul_of_nonneg_right t p.U.le)
  exact le_of_eq (by have := p.sqrt; have := p.z.o; field_simp)

theorem scaled_cost :
    xParam m/(R r*v.Q) ≤ 1/96/(d.R*w.q) :=
  fraction p.z.xmax (by norm_num) (mul_pos p.z.e.rp p.t.q)
    (mul_le_mul p.z.lower p.floor p.t.q.le p.z.R0.le)

end Boxed

end Test

#print axioms Test.Boxed.residual
#print axioms Test.Boxed.rootB
#print axioms Test.Boxed.main_signal
#print axioms Test.Boxed.second_signal
end Erdos1020.Slice.Traces.Outer
