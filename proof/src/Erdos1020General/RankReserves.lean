import Erdos1020General.RankCertified

/-! Certify the square roots by their signs and squared inequalities. -/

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

theorem debit0 : 0 ≤ upperDebit m r :=
  div_nonneg (sub_nonneg.mpr (h.p.B.trans h.p.B1)) (h.p.b0.trans_le h.p.b).le

theorem dev (u : Budget g b z) : Costs m r G H z.w.a z.w.b := by
  refine ⟨u.a,u.b0,?_,?_⟩
  · have j := h.a.lim.mm
    have d := sub_nonneg.mpr h.a.vu
    have a : 0 ≤ g.a^2 - b.M - energy m r G H := by linarith only [j,d]
    have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.debit0 h.p.debit 2) h.v0
    have x : energy m r G H*((upWeight m r/lowWeight (m+1) r)^2-energy m r G H)
        ≤ b.M*(g.a^2-b.M) := by
      unfold upperDebit at w
      linarith only [w,mul_nonneg d a]
    have t : 0 ≤ b.M*(g.a^2-b.M) :=
      mul_nonneg h.a.lim.mp.le (by linarith only [j,h.a.lim.mp])
    exact (mul_le_mul_of_nonneg_left x (div_nonneg h.p.R0.le h.p.d0.le)).trans
      ((mul_le_mul_of_nonneg_right (fraction h.p.upper h.p.U0.le h.p.s.dp h.p.d) t).trans u.first)
  · have v := add_nonneg h.v0 (mul_nonneg (sq_nonneg (xParam m)) h.a.dn)
    exact (mul_le_mul h.a.vu h.square v h.a.lim.mp.le).trans u.second

theorem c0 : 0 ≤ lo r (n-r) := by
  rw [lo_eq h.p.hm' h.p.hr h.q.f.ground]
  exact div_nonneg (mul_nonneg h.p.x.le h.p.R0.le) h.p.t0.le

theorem res (u : Budget g b z) : Residual m r G H z.w.u := by
  have p := h.p
  have hm := p.hm
  have r := p.s.cp
  have w := h.a.lim.wp
  have e := mul_nonneg h.eh0 (sub_nonneg.mpr h.el1)
  have f := mul_nonneg p.x.le r.le
  refine ⟨(add_nonneg e (mul_nonneg r.le w)).trans u.u,
    xParam m*g.c*b.w,mul_nonneg f w,?_,?_⟩
  · have q := pow_le_pow_left₀ h.c0 (p.scale h.q.f.ground) 2
    have y := mul_nonneg h.a.dn (mul_nonneg h.e0 (sub_nonneg.mpr h.e1))
    rw [mul_assoc,mul_pow]
    exact mul_le_mul q h.variation y (sq_nonneg _)
  · have l := (reward_bound h.q.f (by omega) h.q.o).1
    have j := mul_le_mul h.a.eh (sub_le_sub_left h.a.el _) (sub_nonneg.mpr h.e1) h.eh0
    linarith only [mul_le_mul_of_nonneg_left l h.e0,mul_le_mul_of_nonneg_left j p.x.le,
      mul_le_mul_of_nonneg_left u.u p.x.le]

theorem cut_max (w : Nonnegative z) :
    z.d.cut (energy m r G H) ≤ z.d.K+(z.d.p+z.d.bump)*b.M :=
  add_le_add_right (mul_le_mul_of_nonneg_left h.a.vu w.valid.nu0) _

theorem cut_nonneg (w : Nonnegative z) : 0 ≤ z.d.cut (energy m r G H) :=
  add_nonneg w.k0 (mul_nonneg w.valid.nu0 h.v0)

theorem miss (w : Nonnegative z) (u : Budget g b z) :
    Penalty n m r z.w.j (z.d.cut (energy m r G H)) := by
  have x := h.p.x
  have k := h.p.s.kp
  have s := h.p.signal_upper h.q.f.ground
  refine ⟨u.j,s.trans ?_,?_⟩
  · have e := mul_le_mul_of_nonneg_right h.p.xmax (mul_nonneg (sq_nonneg g.sig) k.le)
    linarith only [mul_le_mul_of_nonneg_left (e.trans u.width) x.le]
  · have e := mul_le_mul s (h.cut_max w) (h.cut_nonneg w) (by positivity)
    linarith only [e,mul_le_mul_of_nonneg_left u.depth (sq_nonneg (xParam m))]

theorem trial (q : Rates z.rt z.s) (w : Nonnegative z) (v : FinalPrices g b z)
    (s : Steps g b z) (u : Budget g b z) : Trial z m r G H :=
  ⟨q,h.domain_ok q s,h.prices_ok w v,v.top.trans s.m.symm,
    s.rate.trans (sub_le_sub_left h.p.high_l _),h.price_cut q s,h.res u,h.miss w u,h.dev u⟩

end Case

end Test

#print axioms Test.Case.dev
#print axioms Test.Case.res
#print axioms Test.Case.miss
#print axioms Test.Case.trial
end Erdos1020.Slice.Traces.Low
