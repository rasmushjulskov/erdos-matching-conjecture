import Erdos1020General.OuterRootChecks

/-! Interpret the final variance floor and the cap. Convert the reciprocal-rank gain into a finite-slice gain. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

structure Loaded (i m r : ℕ) {l n : ℕ} (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ)
    (v : Report) (a : Experiment l n) (q : Quota ℝ) (y : Root ℝ) : Prop where
  s : Boxed i m r d b w v
  t : Prepared d b w y q
  h : Observed m r v a
  u : RangeAt b r v (a.V r)
  f : q.nu*(R r*v.w) ≤ a.V r

namespace Loaded
variable {i l : ℕ} {d : Rank ℝ} {b : Slab ℝ} {w : Rates ℝ} {v : Report}
  {a : Experiment l n} {q : Quota ℝ} {y : Root ℝ} (p : Loaded i m r d b w v a q y)
include p

theorem scale : R r*v.w ≤ q.b :=
  (mul_le_mul p.s.z.upper p.s.wW p.s.W.le p.s.z.ru.le).trans p.t.k.scale

theorem floor : y.v*v.w ≤ a.V r := by
  apply le_trans _ p.f
  have t := mul_le_mul_of_nonneg_right p.t.u.va p.s.W.le
  linarith only [t,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right p.s.z.lower p.t.h.nu.le) p.s.W.le]

theorem V : 0 < a.V r := (mul_pos p.t.u.v p.s.W).trans_le p.floor
theorem d0 : 0 < q.d0 := p.t.h.eps.trans_lt p.t.h.ge

theorem upper : q.cap = 0 ∨ a.V r ≤ q.cap*(q.d0*(R r*v.w)) ∧ 0 < q.cap := by
  rcases p.t.k.cap with h|⟨c,bh,d⟩
  · exact Or.inl h.1
  right
  rw [← mul_assoc]
  exact ⟨(p.u.2.resolve_left bh.ne').trans (mul_le_mul_of_nonneg_right d p.s.nw.le),c⟩

theorem finite : q.extra*(((r-1:ℕ):ℝ)*q.Z) ≤ q.d0*(R r*v.w) := by
  have r1 := p.s.z.hr
  have a := mul_le_mul p.s.z.lower p.s.f.1 p.s.t.L.le p.s.z.R0.le
  have f := mul_le_mul_of_nonneg_left a p.d0.le
  have b := p.t.k.extra.trans (mul_le_mul f p.s.z.urat
    (div_nonneg (sub_nonneg.mpr p.s.z.e.up) p.s.z.ru.le) (mul_pos p.d0 p.s.nw).le)
  rw [mul_one_div,le_div_iff₀ p.s.z.rp] at b
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  linarith only [b]

theorem rat : inflation n (r-1) ≤ q.f := (p.s.z.thin p.h.shape).1.trans p.t.k.f
theorem ell : Clip.ell n (r-1) ≤ q.f := (p.s.z.thin p.h.shape).2.trans p.t.k.f
theorem ceiling : lambda m r ≤ q.lam := p.s.z.lam.trans p.t.k.lam

theorem lp : 0 < lambda m r := by
  unfold lambda
  have c := p.s.z.xmax.trans_lt (p.s.z.e.x.trans_le p.s.z.lower)
  exact one_div_pos.mpr (sub_pos.mpr ((div_lt_one p.s.z.R0).mpr c))

theorem centering (j : Fin n) : a.a j ≤ lambda m r := by
  rcases le_total (a.a j) 0 with l|l
  · exact l.trans p.lp.le
  apply sub_nonpos.mp
  rw [← p.h.center,← avg_const p.h.ne (a.a j-lambda m r)]
  exact avg_mono ((p.h.order j).1 l)

theorem lead :
    (v.site m r+xParam m*v.bar)/R r ≤
      (1+1/96)*d.zf*b.S*b.W+1/96*(1/96*w.sb)/d.R := by
  rw [add_div]
  have w := mul_le_mul p.s.f.2.2.2 p.s.wW p.s.W.le p.s.t.S.le
  have t := mul_nonneg (by norm_num : (0:ℝ) ≤ 1/96) p.s.t.sb
  have g := mul_le_mul_of_nonneg_left p.s.barred p.s.z.x.le
  have l := mul_le_mul_of_nonneg_right p.s.z.xmax t
  refine add_le_add ((p.s.z.site p.s.h).trans ?_)
    (fraction (g.trans l) (mul_nonneg (by norm_num) t) p.s.z.e.rp p.s.z.lower)
  rw [mul_assoc ((1+1/96)*d.zf)]
  exact mul_le_mul_of_nonneg_left w (mul_nonneg (by norm_num) p.s.z.p.zf.le)

theorem label (j : Fin n) : a.a j ≤ q.Z := by
  rcases p.t.k.label with l|l
  · exact (p.centering j).trans (p.s.z.lam.trans l)
  have f := p.h.shape.room
  have r1 := p.s.z.hr
  have u : 0 ≤ inflation n r := div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega)))
    (sub_nonneg.mpr (by exact_mod_cast (show r ≤ n by omega)))
  apply (p.h.order j).2.trans
  rw [show inflation n r*(v.site m r+xParam m*v.bar)/(R r*v.Q) =
    inflation n r*(v.site m r+xParam m*v.bar)/R r/v.Q by
    have := p.s.z.R0; have := p.s.Q; field_simp]
  apply le_trans _ l
  have x := p.s.z.p.zf
  have y := p.s.t.S
  have z := p.s.t.W0
  have k := p.s.t.sb
  have e := p.s.z.e.rp
  have c := p.s.z.p.fr
  have s := mul_le_mul_of_nonneg_left p.lead u
  rw [← mul_div_assoc] at s
  exact fraction (s.trans (mul_le_mul_of_nonneg_right (p.s.z.scale p.h.shape) (by positivity)))
    (by positivity) p.s.t.q p.s.floor

end Loaded

end Test

#print axioms Test.Loaded.upper
#print axioms Test.Loaded.finite
#print axioms Test.Loaded.label
end Erdos1020.Slice.Traces.Outer
