import Erdos1020General.RankLedger

/-! Lower the retained price by a tangent line. This supplies a uniform credit at the minimum score. -/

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

namespace Case
variable (h : Case i m r g b M T G H)
include h

variable {t : Ledger ℝ}

theorem phi (s : Rates z.rt z.s) (c : Charges g b z t) :
    0 ≤ z.origin (inclusion m r) ∧ z.origin (inclusion m r) ≤ t.price ∧
    (z.s.p+z.s.z*z.s.q)/g.U ≤ z.origin (inclusion m r) := by
  obtain ⟨P,Q,k⟩ := s.has
  have p := add_nonneg k.pn (mul_nonneg (s.use.a0.trans s.use.az) k.qn)
  exact ⟨div_nonneg p h.p.l0.le,
    (div_le_div_of_nonneg_left p h.p.s.lp h.p.low).trans c.phi,
    div_le_div_of_nonneg_left p h.p.l0 h.p.high_l⟩

theorem grad (s : Rates z.rt z.s) (c : Charges g b z t) :
    0 ≤ z.lip (inclusion m r) ∧ z.lip (inclusion m r) ≤ t.grad := by
  obtain ⟨P,Q,k⟩ := s.has
  exact ⟨div_nonneg k.qn h.p.l0.le,
    (div_le_div_of_nonneg_left k.qn h.p.s.lp h.p.low).trans c.grad⟩

theorem zeta (c : Charges g b z t) : t.zeta ≤ reward m r (excess r G H) := by
  have p := h.p
  have x := p.x
  exact c.zeta.trans (fraction (mul_le_mul p.d (sub_le_sub_left h.a.eh _)
    (sub_nonneg.mpr h.a.lim.eh1) p.d0.le) (mul_nonneg p.d0.le (sub_nonneg.mpr h.e1))
    (by positivity) (mul_le_mul_of_nonneg_left (add_le_add_right p.xmax 1) (by norm_num)))

theorem kept_min (s : Rates z.rt z.s) (c : Charges g b z t) :
    t.base ≤ kept (inclusion m r) (lowWeight (m+1) r) (xParam m) (energy m r G H)
      (higherLoss m r G H) (mean (r-1) H) (z.origin (inclusion m r)) (z.lip (inclusion m r)) := by
  rcases c.base with e|e
  · exact e.trans (le_max_left _ _)
  have f := h.phi s c
  have a := h.grad s c
  have u := mul_le_mul f.2.2 h.a.hl h.a.lim.h0.le f.1
  have d := fraction a.2 (a.1.trans a.2) h.p.s.lp h.p.low
  have q := h.p.b0.trans_le h.p.e.be
  have y := add_nonneg h.v0 (mul_nonneg (sq_nonneg (xParam m)) h.a.dn)
  have l := mul_le_mul h.p.both h.square y q.le
  have b0 := mul_nonneg (h.p.b0.trans_le h.p.b).le y
  have i := mul_le_mul d l b0 (div_nonneg (a.1.trans a.2) h.p.s.lp.le)
  exact (e.trans (sub_le_sub u i)).trans (le_max_right _ _)

theorem reward_min (s : Rates z.rt z.s) (c : Charges g b z t) :
    let a := z.origin (inclusion m r)
    let k := z.lip (inclusion m r)
    xParam m*t.zeta*(a*((1-g.B)*b.el)+t.base) ≤
      net m r (excess r G H) (mean (r-1) H) (energy m r G H) (higherLoss m r G H) a k := by
  have p := h.p
  have f := (h.phi s c).1
  have y := sub_nonneg.mpr p.B1
  have j := h.a.lim.el0
  have u : 1-g.B ≤ upWeight m r := sub_le_sub_left p.B _
  have l := mul_le_mul_of_nonneg_left (mul_le_mul u h.a.el j (y.trans u)) f
  rw [← mul_assoc _ (upWeight m r)] at l
  have e := mul_le_mul_of_nonneg_left (h.zeta c) p.x.le
  exact mul_le_mul e (add_le_add l (h.kept_min s c))
    (add_nonneg (mul_nonneg f (mul_nonneg y j)) c.bn) (mul_nonneg p.x.le (c.zp.trans (h.zeta c)))

end Case

end Test

#print axioms Test.Case.phi
#print axioms Test.Case.zeta
#print axioms Test.Case.kept_min
#print axioms Test.Case.reward_min
end Erdos1020.Slice.Traces.Low
