import Erdos1020General.OuterLoaded

/-! Retain the saving from the mark variance when converting the tail bound into a bound for the squared noise. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

namespace Loaded
variable {i l : ℕ} {d : Rank ℝ} {b : Slab ℝ} {w : Rates ℝ} {v : Report}
  {a : Experiment l n} {q : Quota ℝ} {y : Root ℝ} (p : Loaded i m r d b w v a q y)
include p

theorem residual : y.G ≤ y.zz*(omegaR m r*v.Q) :=
  p.t.u.tail.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul p.s.z.om p.s.floor p.s.t.q.le p.s.z.o.le) p.t.u.zz.le)

theorem tail : a.tail m r v ≤ (omegaR m r*v.Q)^2*(y.zz^2*v.w-MS a.D a.S) := by
  have t := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ p.t.a.pos.le p.residual 2) p.s.W.le
  have u := pow_le_pow_left₀ (mul_pos p.s.z.o p.s.Q).le
    (mul_le_of_le_one_left p.s.Q.le p.h.shape.high) 2
  have b := mul_le_mul_of_nonneg_right u (variance_nn a.D a.S)
  rw [Experiment.tail,unspent,MS]
  linarith only [t,b,p.s.residual p.t.a p.f]

theorem cost : factorCost m r v.Q (a.tail m r v) ≤
    (xParam m)^2*(y.zz^2*v.w-MS a.D a.S) := by
  have t := mul_le_mul_of_nonneg_left p.tail (sq_nonneg (xParam m/(omegaR m r*v.Q)))
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (mul_pos p.s.z.o p.s.Q).ne'] at t
  exact t

theorem derivative : a.derivative r ≤ 2*(xParam m)^2*(y.zz^2*v.w) := by
  rw [mul_assoc]
  apply p.h.derivative.trans
  exact mul_le_mul_of_nonneg_left (p.cost.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (variance_nn a.D a.S)) (sq_nonneg _))) (by norm_num)

theorem norm : a.norm r ≤ (xParam m)^2*(y.z₀^2*v.w-MS a.D a.S) := by
  have u : 0 ≤ v.shiftCost := div_nonneg (le_max_right _ _) p.s.Q.le
  have e := pow_le_pow_left₀ u p.s.shift 2
  have f := mul_le_mul_of_nonneg_right p.t.u.norm p.s.W.le
  have a : (w.sb/w.q)^2 ≤ (w.sb/w.q)^2/b.L*v.w := by
    conv_lhs => rw [← div_mul_cancel₀ ((w.sb/w.q)^2) p.s.t.L.ne']
    exact mul_le_mul_of_nonneg_left p.s.f.1 (div_nonneg (sq_nonneg _) p.s.t.L.le)
  apply p.h.norm.trans
  linarith only [p.cost,e,mul_le_mul_of_nonneg_left f (sq_nonneg (xParam m)),
    mul_le_mul_of_nonneg_left a (sq_nonneg (xParam m))]

theorem weak : a.norm r ≤ (xParam m)^2*(y.z₀^2*v.w) :=
  p.norm.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (variance_nn _ _)) (sq_nonneg _))

theorem ms : MS a.D a.S ≤ y.z₀^2*v.w := by
  have t : 0 ≤ a.norm r := by
    rw [← Experiment.norm_eq]
    exact Experiment.ev_nn fun _ _ _ _ => sq_nonneg _
  exact sub_nonneg.mp
    (nonneg_of_mul_nonneg_right (t.trans p.norm) (sq_pos_of_pos p.s.z.x))

theorem epsilon : v.shiftCost+xParam m*(y.z₀*Real.sqrt v.w) ≤ q.eps*(R r*v.w) := by
  have c := div_nonneg p.s.t.sb p.s.t.q.le
  have a : w.sb/w.q ≤ (w.sb/w.q/b.L)*v.w := by
    conv_lhs => rw [← div_mul_cancel₀ (w.sb/w.q) p.s.t.L.ne']
    exact mul_le_mul_of_nonneg_left p.s.f.1 (div_nonneg c p.s.t.L.le)
  have f : y.z₀*Real.sqrt v.w ≤ y.z₀/w.A*v.w := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p.s.t.A]
    have t := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left p.s.upper_sqrt p.s.sqrt.le) p.t.u.z.le
    rw [← sq,Real.sq_sqrt p.s.W.le] at t
    linarith only [t]
  have z := mul_nonneg p.t.u.z.le p.s.sqrt.le
  have e := (div_le_iff₀ p.s.z.e.rp).mp p.t.u.eps
  have b := e.trans (mul_le_mul_of_nonneg_left p.s.z.lower p.t.h.eps)
  linarith only [p.s.shift,mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 1/96),
    mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 1/96),
    mul_le_mul_of_nonneg_right p.s.z.xmax c, mul_le_mul_of_nonneg_right p.s.z.xmax z,
    mul_le_mul_of_nonneg_right b p.s.W.le]

theorem second : a.value r^2-q.eps*(R r*v.w)*a.value r ≤
    v.p*(a.V r-a.first r+a.paid r) := by
  refine Experiment.upper_necessary p.h
    (mul_nonneg p.s.z.x.le (mul_nonneg p.t.u.z.le p.s.sqrt.le)) ?_ p.epsilon
  rw [mul_pow,mul_pow,Real.sq_sqrt p.s.W.le]
  exact p.weak

end Loaded

end Test

#print axioms Test.Loaded.cost
#print axioms Test.Loaded.norm
#print axioms Test.Loaded.ms
#print axioms Test.Loaded.second
end Erdos1020.Slice.Traces.Outer
