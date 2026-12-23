import Erdos1020General.LinkPriceOrdinary
import Erdos1020General.LinkPriceFeeProof
import Erdos1020General.LinkPriceShort

/-! Reduction from a family on the score line to the normalized payment.
Only the predecessor of the same rank is assumed. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Pencil.Calc
attribute [local instance] reals
variable {M T : Row n} {z : Axis ℝ} {b : Fees ℝ} {c : LineData ℝ} {P : ℝ}

structure Situation (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ)
    (a : Fin n) (z : Axis ℝ) (b : Fees ℝ) (c : LineData ℝ) (P : ℝ) : Prop where
  frame : Frame m r M T
  line : OnLine (m+1) r G H
  ls : LSStatement m r
  place : Place m r z
  box : Window z (actual n m r) (excess r G H)
  fees : CheckedFees z b
  test : CheckedLine z b c
  start : z.x2 ≤ z.al₀*z.el
  final : Final a
  p0 : 0 ≤ P
  p1 : P ≤ 1
  last : lastMean r a H = mass (actual n m r) (excess r G H)*P

theorem situation (q : Frame m r M T) (o : OnLine (m+1) r G H) (ls : LSStatement m r)
    (p : Place m r z) (v : CheckedFees z b) (d : CheckedLine z b c)
    {t : ℝ} (u : CheckedStart z c t)
    (l : eMin (m+1) r+1/10 ≤ excess r G H) (h : excess r G H ≤ eMin (m+1) r+3/10) :
    ∃ a P, Situation m r M T G H a z b c P := by
  obtain ⟨hl,hh⟩ := p.interval l h
  have g := p.window q.ground hl hh
  have hr := q.hr
  obtain ⟨a,ha⟩ := exists_final (by have := q.within; omega : 0 < n)
  obtain ⟨s,w,_⟩ := last_le q.hm (by omega) q.ground ha o.toPair
  rw [o.densities.2] at w
  exact ⟨a,lastMean r a H/mass (actual n m r) (excess r G H),q,o,ls,p,g,v,d,u.first,
    ha,div_nonneg s g.mass0.le,(div_le_one g.mass0).mpr w,(mul_div_cancel₀ _ g.mass0.ne').symm⟩

namespace Situation
variable (s : Situation m r M T G H a z b c P)
include s

theorem observed : Observed n m r (sample m r a G H) :=
  observe s.frame s.place.hm3 s.ls s.line a

theorem floor :
    z.floor (excess r G H) P ≤ gap m r/lowWeight (m+1) r*(upWeight m r-offMean r a H) := by
  have h := s.box.floor s.start s.p1
  rw [← s.last] at h
  have hr := s.frame.hr
  have u := split_avg a s.frame.hm (by omega) s.frame.ground H
  rw [s.line.densities.2] at u
  rw [eq_sub_of_add_eq u.symm]
  exact h

theorem paid :
    let f := actual n m r
    let x := sample m r a G H
    bill f x.j2+gamma f x.e + carry f/f.F*(LF m r a G H-x.last*muC f x.e x.last)
      ≤ mix f x.m x.p :=
  lower s.frame.hm s.frame.hr s.frame.ground s.final s.ls s.line s.box.guard s.box.kept_pos

theorem debit {D : ℝ} (d : 0 ≤ D)
    (h : let f := actual n m r
         let x := sample m r a G H
         mix f x.m x.p + D ≤ bill f x.j2+(1-f.xi)*((1-x.e)*goalRate f x.e b.G)) :
    let t := mass (actual n m r) (excess r G H)
    t*c.base z (excess r G H)+LF m r a G H+D ≤ t*P*c.ask z (excess r G H) P := by
  intro t
  let f := actual n m r
  let e := excess r G H
  have u := s.paid
  dsimp only [sample] at u h
  rw [s.last] at u
  have v := s.test.standard s.box s.fees
  have w := mul_le_of_le_one_left d ((div_le_one s.box.g.F).mpr s.box.kept_F)
  have a₀ := mul_nonneg s.box.mass0.le s.p0
  have y := mul_le_mul_of_nonneg_left (s.test.ask_bound s.box s.p0 s.p1) a₀
  have r := div_pos s.box.kept_pos s.box.g.F
  apply (mul_le_mul_iff_right₀ r).mp
  dsimp only [t]
  linarith only [u,h,v,w,mul_le_mul_of_nonneg_left y r.le]

theorem plain :
    let t := mass (actual n m r) (excess r G H)
    t*c.base z (excess r G H)+LF m r a G H ≤ t*P*c.ask z (excess r G H) P := by
  intro t
  have u := s.debit (le_refl 0) (by
    dsimp only
    rw [add_zero]
    exact s.observed.upper s.box.g (s.box.budget s.fees))
  simpa only [add_zero] using u

theorem ordinary {t : ℝ} (u : CheckedStart z c t) (h : t ≤ excess r G H) : False := by
  have v := lf_floor s.frame.hm s.frame.hr s.frame.ground a s.ls s.line.toPair s.floor
  rw [s.last] at v
  have w := mul_pos s.box.mass0 (u.exclude s.test s.box s.p0 s.p1 h)
  linarith only [v,w,s.plain]

end Situation

#print axioms situation
#print axioms Situation.floor
#print axioms Situation.debit
#print axioms Situation.ordinary
end Erdos1020.Slice.LinkPrice
