import Erdos1020General.PeakLastMean
import Erdos1020General.LinkPriceCase
import Erdos1020General.LinkPricePayment

/-! Reduction for the last label from a variance bound. The bound
v ≤ L(1-e) is an input, so the fees of LinkPriceFees do not occur.
A positive value of the ordinary floor already excludes the interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice.Near
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Pencil.Calc
attribute [local instance] reals
variable {M T : Row n} {z : Axis ℝ} {v : Cap ℝ} {c : LineData ℝ} {P : ℝ}

theorem upper {s : Numbers} {K V : ℝ} (o : Observed n m r s) (g : Regular (actual n m r) s.e)
    (d : 0 ≤ s.v) (h : s.v ≤ K*(1-s.e)) (l : V ≤ (1-s.e)*K) :
    let f := actual n m r
    mix f s.m s.p+(1-f.xi)*f.b*max 0 (V-s.v) ≤
      bill f s.j2+(1-f.xi)*((1-s.e)*limit f s.e K) := by
  intro f
  have i : 0 < 1-f.xi := by linarith only [g.bound]
  have q : s.D ≤ (ratio f+f.x^4)*(1-s.e) :=
    (le_add_of_nonneg_left d).trans ((o.ceiling g).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ g.saving) (sub_nonneg.mpr g.e1.le)))
  have k : max 0 (V-s.v) ≤ K*(1-s.e)-s.v :=
    max_le (sub_nonneg.mpr h) (by linarith only [l])
  have u := mul_le_mul_of_nonneg_left (add_le_add k
    (mul_le_mul_of_nonneg_left q (sq_nonneg f.x))) g.b0.le
  have w : s.m+(1-f.B)*s.p+f.b*max 0 (V-s.v) ≤ (1-s.e)*limit f s.e K := by
    unfold limit
    linarith only [o.first,u]
  obtain ⟨j,_,eq⟩ := charge_bounds g.toBasic g.theta g.bound
  have y := mul_nonneg (sub_nonneg.mpr g.bound) (mul_nonneg g.B1.le o.p0)
  have pay := mul_nonneg i.le (mul_nonneg (mul_pos g.x0 j).le o.j0)
  rw [eq,mix]
  linarith only [mul_le_mul_of_nonneg_left w i.le,y,pay]

structure Local (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ)
    (a : Fin n) (z : Axis ℝ) (v : Cap ℝ) (c : LineData ℝ) (P : ℝ) : Prop where
  frame : Frame m r M T
  line : OnLine (m+1) r G H
  ls : LSStatement m r
  place : Place m r z
  box : Window z (actual n m r) (excess r G H)
  test : Line z v c
  drift : Drift z c
  start : z.x2 ≤ z.al₀*z.el
  final : Final a
  p0 : 0 ≤ P
  p1 : P ≤ 1
  last : lastMean r a H = mass (actual n m r) (excess r G H)*P
  high : excess r G H ≤ v.eh
  short : energy m r G H ≤ v.L*(1-excess r G H)

theorem case (q : Frame m r M T) (o : OnLine (m+1) r G H) (ls : LSStatement m r)
    (p : Place m r z) (d : Line z v c) (w : Drift z c) (s : z.x2 ≤ z.al₀*z.el)
    (l : z.el ≤ excess r G H) (h : excess r G H ≤ v.eh)
    (k : energy m r G H ≤ v.L*(1-excess r G H)) :
    ∃ a P, Local m r M T G H a z v c P := by
  have g := p.window q.ground l (h.trans (d.end1.trans p.end0).le)
  have hr := q.hr
  obtain ⟨a,ha⟩ := exists_final (by have := q.within; omega : 0 < n)
  obtain ⟨i,j,_⟩ := last_le q.hm (by omega) q.ground ha o.toPair
  rw [o.densities.2] at j
  exact ⟨a,lastMean r a H/mass (actual n m r) (excess r G H),q,o,ls,p,g,d,w,s,
    ha,div_nonneg i g.mass0.le,(div_le_one g.mass0).mpr j,
    (mul_div_cancel₀ _ g.mass0.ne').symm,h,k⟩

namespace Local
variable (s : Local m r M T G H a z v c P)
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

theorem v0 : 0 ≤ energy m r G H := (nonneg _ _).trans (L_sq s.frame G H).le

theorem debit {V : ℝ} (h : V ≤ (1-excess r G H)*v.level z (excess r G H)) :
    let f := actual n m r
    let t := mass f (excess r G H)
    t*c.base z (excess r G H)+LF m r a G H+(1-f.xi)*f.b*missing m r G H V ≤
      t*P*c.ask z (excess r G H) P := by
  intro f t
  let e := excess r G H
  have w : energy m r G H ≤ v.level z e*(1-e) := s.short.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg s.test.sp (sub_nonneg.mpr s.box.l))) s.box.ulo.le)
  have h := upper s.observed s.box.g s.v0 w h
  have u := s.paid
  dsimp only [sample] at u h
  rw [s.last] at u
  have v := s.test.standard s.box s.high
  have d : 0 ≤ (1-f.xi)*f.b*missing m r G H V :=
    mul_nonneg (mul_pos s.box.xi1 s.box.g.b0).le (le_max_left ..)
  have w := mul_le_of_le_one_left d ((div_le_one s.box.g.F).mpr s.box.kept_F)
  have a₀ := mul_nonneg s.box.mass0.le s.p0
  have y := mul_le_mul_of_nonneg_left (s.drift.ask_bound s.box s.p0 s.p1) a₀
  have r := div_pos s.box.kept_pos s.box.g.F
  apply (mul_le_mul_iff_right₀ r).mp
  dsimp only [t,missing] at w ⊢
  linarith only [u,h,v,w,mul_le_mul_of_nonneg_left y r.le]

theorem ordinary {t : ℝ} (u : CheckedStart z c t) (h : t ≤ excess r G H) : False := by
  have y := lf_floor s.frame.hm s.frame.hr s.frame.ground a s.ls s.line.toPair s.floor
  rw [s.last] at y
  have w := mul_pos s.box.mass0 (exclude u s.drift s.test s.box s.p0 s.p1 h)
  have i := s.debit le_rfl
  have k : 0 ≤ (1-(actual n m r).xi)*(actual n m r).b*
      missing m r G H ((1-excess r G H)*v.level z (excess r G H)) :=
    mul_nonneg (mul_pos s.box.xi1 s.box.g.b0).le (le_max_left ..)
  dsimp only at i
  linarith only [y,w,i,k]

end Local

#print axioms upper
#print axioms case
#print axioms Local.debit
#print axioms Local.ordinary
end Erdos1020.Slice.LinkPrice.Near
