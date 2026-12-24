import Erdos1020General.OuterFirstMax

/-! Pay for the mixed term on a thinned sample of a prescribed positive mass. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

namespace Loaded
variable {i l : ℕ} {d : Rank ℝ} {b : Slab ℝ} {w : Rates ℝ} {v : Report}
  {a : Experiment l n} {q : Quota ℝ} {y : Root ℝ} (p : Loaded i m r d b w v a q y)
include p

theorem pick : ∃ j, 0 ≤ a.a j := by
  by_contra! h
  have hn := p.h.shape.room
  have hr := p.s.z.hr
  have ne : (univ : Row n).Nonempty := by
    rw [← card_pos,card_univ,Fintype.card_fin]; omega
  obtain ⟨i,hi⟩ := ne
  exact (h i).ne ((sum_eq_zero_iff_of_nonpos (fun j _ => (h j).le)).mp p.h.zero i hi)

theorem beta :
    q.beta*(1-w.c*v.w) ≤ R r*y.gamma*(w.c*v.w) := by
  have f := mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left p.s.f.1 p.s.t.c.le) 1) p.t.h.beta
  refine (f.trans p.t.k.beta).trans ?_
  have e := mul_le_mul p.s.z.lower p.s.f.1 p.s.t.L.le p.s.z.R0.le
  linarith only [mul_le_mul_of_nonneg_right e (mul_pos p.t.a.gamma p.s.t.c).le]

theorem err : (lambda m r+q.beta)*(xParam m*y.a*(y.z₀^2*v.w)/2) ≤ q.err*a.V r := by
  have c := add_pos_of_pos_of_nonneg p.lp p.t.h.beta
  have f := add_le_add p.ceiling (le_refl q.beta)
  have g := mul_le_mul p.s.z.xmax f c.le (by norm_num)
  have t := mul_le_mul_of_nonneg_right g
    (mul_nonneg p.t.u.a (mul_nonneg (sq_nonneg y.z₀) p.s.W.le))
  have s := (div_le_iff₀ (mul_pos (by norm_num) p.t.u.v)).mp p.t.u.err
  have u := mul_nonneg (by norm_num : (0:ℝ) ≤ 1/96) (c.le.trans f)
  have z : 0 ≤ q.err := le_trans
    (div_nonneg (mul_nonneg (mul_nonneg u p.t.u.a) (sq_nonneg _))
      (mul_nonneg (by norm_num) p.t.u.v.le)) p.t.u.err
  linarith only [t,mul_le_mul_of_nonneg_right s p.s.W.le,mul_le_mul_of_nonneg_left p.floor z]

theorem mixed :
    ∃ j, Experiment.Portion r a j ∧ q.d0*(R r*v.w) ≤ ip (r-1) (lin a.a) j ∧
      mean (r-1) j ≤ q.mass ∧ q.beta*a.paid r-q.err*a.V r ≤ a.mixed r := by
  obtain ⟨i,hi⟩ := p.pick
  obtain ⟨j,h,m,u⟩ := Experiment.portion p.h (mul_pos p.s.t.c p.s.W)
    p.s.lower (p.s.signal p.h p.t.a p.f)
  have l := m.le.trans (mul_le_mul_of_nonneg_left p.s.wW p.s.t.c.le)
  refine ⟨j,h,?_,l.trans p.t.k.mass,?_⟩
  · linarith only [u,mul_le_mul_of_nonneg_right p.t.k.d0 p.s.nw.le]
  have z := Experiment.due_cap p.h h (l.trans p.t.u.a0) p.t.u.a p.ms p.norm
  have e := mul_le_mul_of_nonneg_left z (add_nonneg p.lp.le p.t.h.beta)
  have f : q.beta*(1-mean (r-1) j) ≤ ip (r-1) (lin a.a) j := by
    rw [m]
    exact p.beta.trans u
  exact le_trans (sub_le_sub le_rfl (e.trans p.err)) (Experiment.mixed_lower p.h h hi
    (l.trans_lt p.t.k.lt) f)

theorem exclude (o : PriceBound d b w y q) : False := by
  obtain ⟨P,g,c,pre,gain,g0,g1,endtest⟩ := o _ _ (p.s.fees y)
  obtain ⟨j,t,rj,small,x⟩ := p.mixed
  have u : Experiment.Calibrated m r v a q j P g :=
    ⟨p.h,t,p.t.h,⟨p.s.nw,p.scale⟩,p.f,p.upper,rj,small,p.label,p.ceiling,p.rat,p.ell,
      p.finite,(div_le_iff₀ p.s.nw).mp pre,⟨p.s.h.fees.1,g0,endtest.base.pos.le,g1⟩,
      p.first g gain,p.second,x⟩
  obtain ⟨_,e⟩ := u.extract
  exact EndTest.reject p.t.h endtest e

end Loaded

end Test

#print axioms Test.Loaded.pick
#print axioms Test.Loaded.err
#print axioms Test.Loaded.mixed
#print axioms Test.Loaded.exclude
end Erdos1020.Slice.Traces.Outer
