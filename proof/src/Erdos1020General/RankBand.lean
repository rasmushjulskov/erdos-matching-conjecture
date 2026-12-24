import Erdos1020General.RankGauge

/-! Simultaneous bounds on both adjacent matching sizes, including the infinite rank interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Ordered.Sections
variable {i j : ℕ} {g : Gauge ℝ}

structure InBand (i m r : ℕ) (g : Gauge ℝ) : Prop where
  hm : 96 ≤ m
  hi : 3 ≤ i
  ir : i ≤ r
  e : Basis i g
  s : Scales g
  upper : remR r ≤ g.U
  lt : g.E ≤ lowerFail (m+1) r

open scoped Arithmetic in
def axisTest (i j : ℕ) (d : Gauge Wire) : Check :=
  checkBasis i d &&ₒ checkScales d &&ₒ
  if j = 0 then 1 ≤ₒ d.U &&ₒ d.E ≤ₒ 32/87
  else 1-1/Outer.Test.number j ≤ₒ d.U &&ₒ d.E ≤ₒ atRank j

theorem in_band {b : Gauge Wire} (hi : 3 ≤ i) (hm : 96 ≤ m) (t : Cuts i j r)
    (a : (axisTest i j b).code = true) : InBand i m r b.read := by
  obtain ⟨hl,hu⟩ := t
  have hr := hi.trans hl
  have h := (axisTest i j b).sound a
  unfold axisTest at h
  split_ifs at h with hj
  · obtain ⟨e,s,u,l⟩ := h
    refine ⟨hm,hi,hl,Basis.sound _ _ e,Scales.sound _ s,?_,le_trans l (low_infty hm hr)⟩
    rw [remR,R_eq hr]
    exact (sub_le_self 1 (by positivity : 0 ≤ 1/(r:ℝ))).trans u
  obtain ⟨e,s,u,l⟩ := h
  have v := hu.resolve_left hj
  have x := one_div_le_one_div_of_le (by positivity : 0 < (r:ℝ)) (show (r:ℝ) ≤ j by exact_mod_cast v)
  refine ⟨hm,hi,hl,Basis.sound _ _ e,Scales.sound _ s,?_,le_trans l (low_finite hm hr v)⟩
  rw [remR,R_eq hr]
  exact (sub_le_sub_left x 1).trans u

theorem ratio_inc {a b c d : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (c1 : c ≤ 1)
    (b0 : 0 < b) (d1 : d < 1) (ac : a ≤ c) (bd : b ≤ d) :
    a*b/(1-(1-a)*b) ≤ c*d/(1-(1-c)*d) := by
  have p := a0.trans_le ac
  have t := b0.trans_le bd
  have u := sub_pos.mpr ((mul_le_of_le_one_left b0.le (sub_le_self 1 a0.le)).trans_lt
    (bd.trans_lt d1))
  have v := sub_pos.mpr ((mul_le_of_le_one_left t.le (sub_le_self 1 p.le)).trans_lt d1)
  apply (div_le_div_iff₀ u v).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr ac) (mul_nonneg b0.le (sub_nonneg.mpr d1.le)),
    mul_nonneg p.le (sub_nonneg.mpr bd)]

theorem beta {k : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    lowWeight k r = remR r*lowerFail k r/(1-(1-remR r)*lowerFail k r) := by
  rw [beta_eq hk (by omega),remR,R_eq hr,sub_sub_cancel]

namespace InBand
variable (p : InBand i m r g)
include p

theorem hr : 3 ≤ r := p.hi.trans p.ir
theorem hm' : 2 ≤ m := le_trans (by decide) p.hm
theorem x : 0 < xParam m := x_pos p.hm'
theorem xmax : xParam m ≤ 1/96 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p.hm)
theorem lower : g.R ≤ remR r := by
  have := p.hi
  rw [remR,R_eq p.hr]
  exact p.e.ra.trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast p.ir)) _)
theorem R0 : 0 < remR r := p.e.rp.trans_le p.lower
theorem U0 : 0 < g.U := p.R0.trans_le p.upper
theorem R1 : remR r ≤ 1 := p.upper.trans p.e.u1
theorem ys : 1-g.U ≤ 1/(r:ℝ) := by
  have := p.upper; rw [remR,R_eq p.hr] at this; linarith only [this]
theorem yt : 1/(r:ℝ) ≤ 1-g.R := by
  have := p.lower; rw [remR,R_eq p.hr] at this; linarith only [this]
theorem bound : lowerFail m r ≤ g.F := (high_any p.hm p.hi p.ir).trans p.e.fe
theorem drop : lowerFail (m+1) r ≤ lowerFail m r := lower_drop p.hm' (by have := p.hr; omega)
theorem high : lowerFail (m+1) r ≤ g.F := p.drop.trans p.bound
theorem b0 : 0 < g.b := lt_of_lt_of_le (by norm_num) p.e.bp
theorem B1 : g.B ≤ 1 := by linarith only [p.e.b1]
theorem b : g.b ≤ lowWeight (m+1) r := by
  rw [beta (by have := p.hm; omega) p.hr]
  exact p.e.bt.trans (ratio_inc p.e.rp (p.lower.trans p.R1) p.R1 p.e.ep
    (p.high.trans_lt p.e.f1) p.lower p.lt)
theorem B : lowWeight m r ≤ g.B := by
  rw [beta p.hm' p.hr]
  exact (ratio_inc p.R0 p.R1 p.e.u1 ((p.e.ep.trans_le p.lt).trans_le p.drop)
    p.e.f1 p.upper p.bound).trans p.e.btp
theorem both : lowWeight (m+1) r ≤ g.B := (ordered_weight p.hm' p.hr).trans p.B

end InBand

end Test

#print axioms Test.in_band
#print axioms Test.ratio_inc
#print axioms Test.InBand.b
#print axioms Test.InBand.B
end Erdos1020.Slice.Traces.Low
