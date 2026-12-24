import Erdos1020General.OuterBoxed

/-! The lower singleton probability, the smaller charge, and a uniform positive lower bound for the normalizing price. -/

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

theorem narrow : v.p'/d.I ≤ v.low+(1/10)*(1-d.b)/d.E := by
  have a := mul_le_mul_of_nonneg_right p.z.low_fee p.pp
  have f := (mul_le_mul_of_nonneg_right p.z.up (by norm_num : (0:ℝ) ≤ 1/10))
  have g : 0 ≤ 1-d.b :=
    (up_pos (show 2 ≤ m+1 by have := p.z.hm; omega)
      (by have := p.z.hr; omega : 2 ≤ r)).le.trans p.z.up
  have u : v.p'/d.I-v.low ≤ (1/10)*(1-d.b)/lowerFail (m+1) r := by
    rw [le_div_iff₀ p.z.elo]
    simp only [div_eq_mul_inv] at a ⊢
    linarith only [a,f,p.h.least]
  linarith only [u,fraction (le_refl ((1/10)*(1-d.b))) (mul_nonneg (by norm_num) g)
    p.z.e.ep p.z.lt]

theorem top : v.p' ≤ w.top := by
  have t := p.narrow.trans (add_le_add p.upper le_rfl)
  rw [div_le_iff₀ p.z.e.ip,mul_comm _ d.I] at t
  exact t.trans p.j.top

theorem single : feeLow m r*v.p' ≤ b.S*v.w := by
  have a := mul_nonneg p.z.top_pos.le p.h.fees.1
  exact (le_add_of_nonneg_left a).trans
    (p.h.eq.le.trans (mul_le_mul_of_nonneg_right p.f.2.2.2 p.W.le))

theorem last : v.p' ≤ w.last := by
  rcases p.j.last with h|h
  · exact p.top.trans h
  have a := mul_le_mul_of_nonneg_right p.z.low_fee p.pp
  have k := mul_le_mul_of_nonneg_right p.z.lt p.pp
  have u := p.single.trans (mul_le_mul_of_nonneg_left p.wW p.t.S.le)
  apply le_trans _ h
  rw [le_div_iff₀ p.z.e.ep]
  rw [div_mul_eq_mul_div,div_le_iff₀ p.z.e.ip] at a
  linarith only [a,k,mul_le_mul_of_nonneg_right u p.z.e.ip.le]

theorem share : v.p'/v.w ≤ b.S/d.T₁ := by
  rw [div_le_div_iff₀ p.W p.z.p.T₁,mul_comm]
  exact (mul_le_mul_of_nonneg_right p.z.t1 p.pp).trans p.single

theorem second {c : ℝ} (l : v.p'/v.w ≤ c) :
    v.charge m r ≤ d.J*(1-b.s)+d.K*c := by
  apply (min_le_right _ _).trans
  exact add_le_add (mul_le_mul p.z.price2 (sub_le_sub_left p.f.2.2.1 _)
    (sub_nonneg.mpr p.h.fees.2.2.2) p.z.p.J.le)
    (mul_le_mul p.z.fee l (div_nonneg p.pp p.W.le) p.z.p.K.le)

theorem charge : v.charge m r ≤ w.M := by
  rcases p.j.M with h|h|h
  · exact (min_le_left _ _).trans (p.z.price1.trans h)
  · exact (p.second (fraction p.top p.t.top.le p.t.L p.f.1)).trans h
  · exact (p.second p.share).trans h

theorem floor : w.q ≤ v.Q := by
  have a := one_div_le_one_div_of_le p.z.e.rp p.z.lower
  apply p.j.q.trans
  exact le_trans (sub_le_sub p.z.xi_bounds.1 (mul_le_mul p.wW (add_le_add a p.charge)
    (add_nonneg (div_nonneg zero_le_one p.z.R0.le) (p.z.charge_nn p.h)) p.t.W0.le)) p.h.floor

theorem Q : 0 < v.Q := p.t.q.trans_le p.floor

theorem bar : v.bar ≤ xParam m*w.sb :=
  p.h.mean_shift.trans (mul_le_mul_of_nonneg_left (p.z.shift.trans p.j.sb) p.z.x.le)

theorem barred : v.bar ≤ 1/96*w.sb :=
  p.bar.trans (mul_le_mul_of_nonneg_right p.z.xmax p.t.sb)

theorem shift : v.shiftCost ≤ xParam m*(w.sb/w.q) := by
  rw [Report.shiftCost,← mul_div_assoc]
  have s := mul_nonneg p.z.x.le p.t.sb
  exact fraction (max_le p.bar s) s p.t.q p.floor

theorem cap : v.unit m r ≤ d.xi*(w.M*v.w)/(4*d.T₀) := by
  have u := mul_nonneg (p.z.charge_nn p.h) p.W.le
  exact fraction (mul_le_mul p.z.xi_bounds.2 (mul_le_mul_of_nonneg_right p.charge p.W.le)
    u p.z.p.xi.le)
    (mul_nonneg p.z.p.xi.le (mul_nonneg p.t.M p.W.le)) (mul_pos (by norm_num) p.z.p.T₀)
    (mul_le_mul_of_nonneg_left p.z.t0 (by norm_num))

end Boxed

end Test

#print axioms Test.Boxed.top
#print axioms Test.Boxed.last
#print axioms Test.Boxed.charge
#print axioms Test.Boxed.floor
#print axioms Test.Boxed.shift
#print axioms Test.Boxed.cap
end Erdos1020.Slice.Traces.Outer
