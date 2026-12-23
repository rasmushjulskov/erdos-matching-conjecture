import Erdos1020General.RankPanel

/-! Pass from the subset of a cell given by its endpoints to all the bounds used in that cell. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Ordered.Sections
variable {i j : ℕ} {g : Gauge ℝ}

variable {b : Panel ℝ} {z : Design ℝ}

theorem toCase (q : Scene m r M T G H) (p : InBand i m r g) (s : Limits g b)
    (w : Here m r b (excess r G H) (energy m r G H)) : Case i m r g b M T G H := by
  have hm := q.hm
  have hr := q.f.hr
  have el : b.el ≤ excess r G H := by linarith only [s.e0,p.left,w.low]
  have eh : excess r G H ≤ b.eh := by linarith only [s.e1,p.right,w.high]
  have up := up_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have f := q.excess_range
  refine ⟨q,p,s,el,eh,?_,?_,w.vl,w.vu,cost_pos q.f G H,?_⟩
  · rw [q.o.densities.2]
    exact s.hl.trans (mul_le_mul (sub_le_sub_left p.both _) (sub_le_sub_left eh _)
      (sub_nonneg.mpr s.eh1) up.le)
  · rw [q.o.densities.2]
    exact (mul_le_mul (sub_le_sub_left p.b _) (sub_le_sub_left el _)
      (sub_nonneg.mpr f.2) (sub_nonneg.mpr (p.e.be.trans p.B1))).trans s.hu
  · have u := add_le_add p.price (pow_le_pow_left₀ p.x.le p.xmax 4)
    have a := p.s.ap
    have d := mul_le_mul u (sub_le_sub_left el _) (sub_nonneg.mpr f.2) (by positivity)
    have e := (loss_max q).trans d
    linarith only [e,w.vl,s.du]

namespace Case
variable (h : Case i m r g b M T G H)
include h

theorem h0 : 0 ≤ mean (r-1) H := h.a.lim.h0.le.trans h.a.hl
theorem h1 : mean (r-1) H ≤ 1 := h.a.hu.trans h.a.lim.h1
theorem v0 : 0 ≤ energy m r G H := h.a.lim.v0.trans h.a.vl
theorem e0 : 0 ≤ excess r G H := h.a.lim.el0.trans h.a.el
theorem e1 : excess r G H ≤ 1 := h.a.eh.trans h.a.lim.eh1
theorem el1 : b.el ≤ 1 := h.a.el.trans h.e1
theorem eh0 : 0 ≤ b.eh := h.e0.trans h.a.eh
theorem hu0 : 0 ≤ b.hu := h.h0.trans h.a.hu
theorem square :
    energy m r G H + xParam m^2*higherLoss m r G H ≤ b.M+(1/96)^2*b.D :=
  add_le_add h.a.vu (mul_le_mul (pow_le_pow_left₀ h.p.x.le h.p.xmax 2) h.a.du h.a.dn (sq_nonneg _))
theorem variation :
    higherLoss m r G H*(excess r G H*(1-excess r G H)) ≤ b.w^2 :=
  (mul_le_mul h.a.du (mul_le_mul h.a.eh (sub_le_sub_left h.a.el _)
    (sub_nonneg.mpr h.e1) h.eh0) (mul_nonneg h.e0 (sub_nonneg.mpr h.e1))
    h.a.lim.d0).trans h.a.lim.ws

end Case

end Test

#print axioms Test.toCase
#print axioms Test.Case.square
#print axioms Test.Case.variation
end Erdos1020.Slice.Traces.Low
