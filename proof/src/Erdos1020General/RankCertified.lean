import Erdos1020General.RankProposals

/-! Check the actual domain and the change of price from the two extreme energies. -/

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

theorem Nonnegative.valid (w : Nonnegative z) : z.d.Valid :=
  ⟨w.s0,w.q0,w.p0,w.pq,w.dn,w.vc0,w.k0,w.endpt⟩

theorem line_price {l U a s k t v B : ℝ} (l1 : l ≤ U) (v0 : 0 ≤ v) (vb : v ≤ B)
    (b0 : 0 < B) (a0 : 0 ≤ a) (az : a ≤ s) (x : U*a ≤ k) (y : U*s ≤ k+t*B) :
    l*Curve.line a s (v/B) ≤ k+t*v := by
  have p := div_nonneg v0 b0.le
  have j := div_le_one_of_le₀ vb b0.le
  have q : 0 ≤ Curve.line a s (v/B) :=
    add_nonneg a0 (mul_nonneg (sub_nonneg.mpr az) p)
  refine (mul_le_mul_of_nonneg_right l1 q).trans ?_
  have e : B*(v/B) = v := mul_div_cancel₀ _ b0.ne'
  unfold Curve.line
  linarith only [mul_le_mul_of_nonneg_right x (sub_nonneg.mpr j),
    mul_le_mul_of_nonneg_right y p,congrArg (fun u : ℝ => t*u) e]

namespace Case
variable (h : Case i m r g b M T G H)
include h

theorem prices_ok (w : Nonnegative z) (u : FinalPrices g b z) : Fits z.d m r G H := by
  have p := h.p
  have f := (p.upper_price h.h0 h.a.hu h.a.lim.h1).trans u.s
  refine ⟨w.valid,f,⟨g.f,p.s.fp,p.reduction,p.s.fd.trans p.d,
    (sub_le_sub f le_rfl).trans u.q⟩,u.low.trans p.floor_tilt,u.high.trans p.floor_tilt,
    ?_,?_,?_,h.a.vu.trans_eq u.top.symm⟩
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h.a.hl _) w.q0).trans
      (u.cap.trans (mul_le_mul_of_nonneg_right p.b w.vc0))
  · have d := add_nonneg w.k0 (mul_nonneg w.dn w.vc0)
    have l := sub_nonneg.mpr p.B1
    have r : 1-g.B ≤ normF m r*upWeight m r :=
      (show 1-g.B ≤ upWeight m r from sub_le_sub_left p.B _).trans
        (le_mul_of_one_le_left (sub_nonneg.mpr (p.B.trans p.B1)) (factor_one _ _))
    exact (mul_le_mul_of_nonneg_right p.both d).trans (u.first.trans
      (mul_le_mul r h.a.el h.a.lim.el0 (l.trans r)))
  · exact (mul_le_mul_of_nonneg_left h.a.hu w.valid.nu0).trans (u.last.trans p.b)

theorem domain_ok (q : Rates z.rt z.s) (u : Steps g b z) : Domain m r z.rt.c z.rt.h := by
  have f := sub_le_sub_left h.p.xmax 1
  have a : 0 ≤ 1-eMin (m+1) r := sub_nonneg.mpr (h.q.e.trans h.e1)
  have c := mul_le_mul (add_le_add_right (pow_le_pow_left₀ h.p.x.le h.p.xmax 2) 1)
    h.p.one_ratio a (by norm_num)
  exact ⟨c.trans (u.c.trans (mul_le_mul_of_nonneg_left f q.use.d.c.le)),
    h.p.high_l.trans (u.h.trans (mul_le_mul_of_nonneg_left f q.use.d.h.le))⟩

theorem price_cut (q : Rates z.rt z.s) (u : Steps g b z) :
    inclusion m r * Curve.line z.rt.a z.s.z (energy m r G H/z.rt.m) ≤
      z.d.cut (energy m r G H) := by
  rw [u.m]
  exact line_price h.p.high_l h.v0 h.a.vu h.a.lim.mp q.use.a0 q.use.az u.cut0 u.cut1

end Case

end Test

#print axioms Test.line_price
#print axioms Test.Case.prices_ok
#print axioms Test.Case.domain_ok
#print axioms Test.Case.price_cut
end Erdos1020.Slice.Traces.Low
