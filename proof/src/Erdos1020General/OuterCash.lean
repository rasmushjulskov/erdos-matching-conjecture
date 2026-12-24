import Erdos1020General.OuterExpense

/-! Charge the part common to the singleton samples. For any proposed lower endpoint the second bound is affine in the avoidance probability. -/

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

theorem energy : v.E ≤ w.cost*v.w := by
  have t := p.h.norm p.t.up p.t.u1 p.z.total p.z.one p.f.2.2.1
  apply t.trans
  apply mul_le_mul_of_nonneg_right _ p.W.le
  apply le_trans _ p.j.cost
  have e : 0 ≤ weightCap d.C d.C₁ w.rate :=
    add_nonneg p.z.p.C.le (mul_nonneg p.z.p.C₁.le
      (sub_nonneg.mpr ((le_div_iff₀ p.t.up).mpr (by simpa using p.t.u1))))
  have u : 0 ≤ 1+(w.rate-1)*b.s := by
    linarith only [mul_nonneg p.t.up.le p.t.s,p.t.s1]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (pow_le_pow_left₀ p.z.x.le p.z.xmax 2)) e) u)

theorem entry_cost :
    (1-lowerFail (m+1) r)*(v.p/(R r*v.w))+lowerFail (m+1) r*(v.p'/v.w/d.I) ≤ b.S := by
  apply le_of_mul_le_mul_right _ p.W
  have a := mul_le_mul_of_nonneg_right p.z.low_fee p.pp
  have q : (1-lowerFail (m+1) r)*(v.p/(R r*v.w))*v.w = feeTop m r*v.p := by
    rw [p.z.top_eq]
    have := p.z.R0
    have := p.W
    field_simp
  have u : lowerFail (m+1) r*(v.p'/v.w/d.I)*v.w = lowerFail (m+1) r/d.I*v.p' := by
    have := p.W
    have := p.z.e.ip
    field_simp
  rw [add_mul,q,u]
  exact (add_le_add le_rfl a).trans (p.h.eq.le.trans
    (mul_le_mul_of_nonneg_right p.f.2.2.2 p.W.le))

theorem common_cost :
    (1-d.F+d.R*d.F/d.I)*(v.p/(R r*v.w)) ≤ b.S := by
  let e := lowerFail (m+1) r
  let X := v.p/(R r*v.w)
  have ok : d.R ≤ d.I := (p.z.e.ur.trans p.z.e.up).trans
    ((le_add_of_nonneg_right (div_nonneg (by norm_num) p.z.ip.le)).trans p.z.e.inc)
  have u := mul_nonneg (sub_nonneg.mpr p.z.high)
    (sub_nonneg.mpr ((div_le_one p.z.e.ip).mpr ok))
  have a : d.R*X ≤ v.p'/v.w := by
    calc
      _ ≤ R r*X := mul_le_mul_of_nonneg_right p.z.lower (div_nonneg p.h.fees.1 p.nw.le)
      _ = v.p/v.w := by
        have := p.z.R0
        have := p.W
        unfold X
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right p.h.fees.2.1 p.W.le
  have f := mul_le_mul_of_nonneg_right u (show 0 ≤ X from div_nonneg p.h.fees.1 p.nw.le)
  have g := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a p.z.e.ip.le) p.z.elo.le
  apply le_trans _ p.entry_cost
  change (1-d.F+d.R*d.F/d.I)*X ≤ (1-e)*X+e*(v.p'/v.w/d.I)
  unfold e
  simp only [div_eq_mul_inv] at f g ⊢
  linarith only [f,g]

theorem interval {s : ℝ} (a : 0 ≤ s) (h : s ≤ v.p') :
    (1-d.E)*(v.p/(R r*v.w))+d.E*s/(b.W*d.I) ≤ b.S ∨
    (1-d.F)*(v.p/(R r*v.w))+d.F*s/(b.W*d.I) ≤ b.S := by
  let X := v.p/(R r*v.w)
  let Y := s/(b.W*d.I)
  have u : Y ≤ v.p'/v.w/d.I := by
    rw [show Y = s/b.W/d.I by unfold Y; have := p.t.W0; have := p.z.e.ip; field_simp]
    exact div_le_div_of_nonneg_right (fraction h p.pp p.W p.wW) p.z.e.ip.le
  have t : (1-lowerFail (m+1) r)*X+lowerFail (m+1) r*Y ≤ b.S :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left u p.z.elo.le)).trans p.entry_cost
  rw [mul_div_assoc,mul_div_assoc d.F]
  change (1-d.E)*X+d.E*Y ≤ b.S ∨ (1-d.F)*X+d.F*Y ≤ b.S
  rcases le_total X Y with j|j
  · left
    linarith only [t,mul_nonneg (sub_nonneg.mpr p.z.lt) (sub_nonneg.mpr j)]
  · right
    linarith only [t,mul_nonneg (sub_nonneg.mpr p.z.high) (sub_nonneg.mpr j)]

theorem fees (y : Root ℝ) :
    Fees (Assignment d b w y) (v.p/(R r*v.w)) v.p' :=
  ⟨p.pp,p.last,p.common_cost,fun _ a h => p.interval a h⟩

end Boxed

end Test

#print axioms Test.Boxed.energy
#print axioms Test.Boxed.fees
end Erdos1020.Slice.Traces.Outer
