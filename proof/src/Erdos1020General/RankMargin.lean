import Erdos1020General.RankOwed

/-! Affine interpolation of the strict final margin and elimination of each tested low-region cell. -/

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

theorem affine_ends {a b k h l v u : ℝ} (p : 0 < u) (x : l ≤ v) (y : v ≤ u)
    (left : a*l+b < h*Curve.line k 1 (l/u)) (right : a*u+b < h) :
    a*v+b < h*Curve.line k 1 (v/u) := by
  have t : a*u+b < h*Curve.line k 1 (u/u) := by
    simpa [Curve.line,p.ne'] using right
  unfold Curve.line at left t ⊢
  simp only [div_eq_mul_inv] at left t ⊢
  rcases le_total a (h*(1-k)*u⁻¹) with c|c
  · linarith only [left,mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr c)]
  · linarith only [t,mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr c)]

variable {t : Ledger ℝ}

theorem Case.margin (h : Case i m r g b M T G H) (q : Rates z.rt z.s) (s : Steps g b z)
    (f : Bill g b z t) :
    t.price*(g.B*energy m r G H+1/96*t.charge)+1/96*t.extra <
      mean (r-1) H*z.ask (energy m r G H) := by
  rw [Design.ask,s.m]
  have p := h.a.lim.mp
  have a : 0 ≤ Curve.line z.rt.k 1 (energy m r G H/b.M) := by
    have d := sub_nonneg.mpr (div_le_one_of_le₀ h.a.vu p.le)
    unfold Curve.line
    linarith only [mul_nonneg q.use.k0 d,div_nonneg h.v0 p.le]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h.a.hl a)
  have e := affine_ends (a := t.price*g.B) (b := t.price*(1/96*t.charge)+1/96*t.extra)
    (h := b.hl) (k := z.rt.k) p h.a.vl h.a.vu (by
      unfold Curve.line; linarith only [f.low]) (by linarith only [f.high])
  linarith only [e]

structure Good (g : Gauge ℝ) (b : Panel ℝ) (z : Design ℝ) (t : Ledger ℝ) : Prop where
  limits : Limits g b
  rates : Rates z.rt z.s
  valid : Nonnegative z
  final : FinalPrices g b z
  steps : Steps g b z
  budget : Budget g b z
  charges : Charges g b z t
  bill : Bill g b z t

theorem Good.win (w : Good g b z t) (q : Scene m r M T G H) (p : InBand i m r g)
    (d : Here m r b (excess r G H) (energy m r G H)) : Defeat z m r G H := by
  have h := toCase q p w.limits d
  exact ⟨h.trial w.rates w.valid w.final w.steps w.budget,
    lt_of_le_of_lt (h.debt_max w.rates w.valid w.budget w.charges w.bill)
      (h.margin w.rates w.steps w.bill)⟩

end Test

#print axioms Test.affine_ends
#print axioms Test.Case.margin
#print axioms Test.Good.win
end Erdos1020.Slice.Traces.Low
