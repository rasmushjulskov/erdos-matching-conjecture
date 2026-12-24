import Erdos1020General.RankFee
import Erdos1020General.RankChain
import Erdos1020General.FirstStrips

/-! The data needed for a single low-region comparison. All prices are on the same scale. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

structure Expenses (α : Type) where
  a : α
  b : α
  u : α
  j : α

structure Design (α : Type) where
  d : Plan α
  rt : Test.Rate α
  s : Test.Knot α
  w : Expenses α

def Design.origin (z : Design ℝ) (l : ℝ) := (z.s.p+z.s.z*z.s.q)/l
def Design.lip (z : Design ℝ) (l : ℝ) := z.s.q/l
def Design.ask (z : Design ℝ) (v : ℝ) := Curve.line z.rt.k 1 (v/z.rt.m)

structure Trial (z : Design ℝ) (m r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop where
  rates : Test.Rates z.rt z.s
  dom : Domain m r z.rt.c z.rt.h
  prices : Fits z.d m r G H
  top : z.d.top = z.rt.m
  rate : z.rt.g ≤ 1-inclusion m r
  cut : inclusion m r * Curve.line z.rt.a z.s.z (energy m r G H/z.rt.m) ≤
    z.d.cut (energy m r G H)
  res : Residual m r G H z.w.u
  miss : Penalty n m r z.w.j (z.d.cut (energy m r G H))
  dev : Costs m r G H z.w.a z.w.b

theorem Trial.realize (q : Scene m r M T G H) {z : Design ℝ} (t : Trial z m r G H) :
    ∃ P Q, Curve.Quote z.rt.c z.rt.h (inclusion m r) (energy m r G H)
      (z.origin (inclusion m r)) (z.lip (inclusion m r)) (z.ask (energy m r G H))
      (z.d.cut (energy m r G H)) P Q := by
  have hr := q.f.hr
  have v := energy_nonneg (by omega) q.f.within m G H
  obtain ⟨P,Q,h⟩ := t.rates.has
  exact ⟨_,_,t.rates.use.quote h (incl_pos q.f.hm hr) (incl_lt hr m).le t.rate v
    (t.prices.bound.trans_eq t.top) le_rfl t.cut⟩

def kept (l b x v D₀ h a k : ℝ) := max 0 (a*h-k/l*(b*(v+x^2*D₀)))

def net (m r : ℕ) (e h v D₀ a k : ℝ) :=
  xParam m*reward m r e *
    (a*upWeight m r*e + kept (inclusion m r) (lowWeight (m+1) r) (xParam m) v D₀ h a k)

theorem Scene.excess_range (q : Scene m r M T G H) : 0 ≤ excess r G H ∧ excess r G H ≤ 1 := by
  have hr := q.f.hr
  rw [← gap_mean q.f.within.le]
  exact (q.o.gap_prob (by omega)).mean_range

theorem Scene.nonpos (q : Scene m r M T G H) : avgSlack m r G H ≤ 0 := by
  have hm := q.hm
  exact (reward_bound q.f (by omega) q.o).2.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (x_pos q.f.hm).le)
      (reward_pos q.f.hm q.f.hr q.excess_range.2))

theorem Scene.credit (q : Scene m r M T G H) {c h v a k s u : ℝ} {P Q : ℝ → ℝ}
    (cap : Cap m r G H c h) (g : Curve.Quote c h (inclusion m r) v a k s u P Q) :
    avgSlack m r G H*(a*upWeight m r*excess r G H+held m r G H P Q) ≤
      -net m r (excess r G H) (mean (r-1) H) (energy m r G H) (higherLoss m r G H) a k := by
  have hm := q.hm
  have hr := q.f.hr
  have e := q.excess_range
  have p := q.o.toPair
  have l := max_le (held_pos p cap g) (held_bound q.f (by omega) p q.ls cap g q.nonpos)
  have w := mul_nonneg (mul_nonneg g.pos (up_pos q.f.hm (by omega : 2 ≤ r)).le) e.1
  unfold net kept
  rw [← neg_mul,← neg_mul]
  exact (mul_le_mul_of_nonneg_right (reward_bound q.f (by omega) q.o).2
    (add_nonneg w (held_pos p cap g))).trans
      (mul_le_mul_of_nonpos_left (add_le_add_right l _)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (x_pos q.f.hm).le)
          (reward_pos q.f.hm hr e.2)))

#print axioms Trial.realize
#print axioms Scene.credit
end Erdos1020.Slice.Traces.Low
