import Erdos1020General.OuterRoots

/-! The signal gives an improved variance floor. Iterate using only the preceding proved floor. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

namespace Boxed
variable {i l : ℕ} {d : Rank ℝ} {b : Slab ℝ} {w : Rates ℝ} {v : Report}
  {a : Experiment l n} {q : Quota ℝ} {y : Root ℝ} (p : Boxed i m r d b w v)
include p

variable {u G g : ℝ}

theorem gain (h : Pulse d w u G g) :
    g ≤ omegaR m r/R r*(1-v.bar/v.Q)-xParam m/(R r*v.Q)*
      (d.xi*w.M/(4*d.T₀)+w.B*(G+1/96*d.xi/(2*w.A))/d.om) := by
  have t := p.z.p.T₀
  have o := p.z.e.om
  have x := p.z.p.xi
  have l := p.t.M
  have f := p.t.B
  have v := h.pos
  have b := p.t.A
  exact h.gain.trans (sub_le_sub p.main_signal
    (mul_le_mul_of_nonneg_right p.scaled_cost (by positivity)))

theorem signal (k : Observed m r v a) (h : Pulse d w u G g)
    (f : u*(R r*v.w) ≤ a.V r) : g*v.u ≤ a.Y := by
  have r0 := p.sqrt
  have q0 := p.Q
  have v0 := p.U
  have x0 := p.z.R0
  have o0 := p.z.o
  have t := k.signal (mul_nonneg h.pos.le r0.le)
    (div_nonneg (mul_nonneg p.t.B v0.le) r0.le)
    (by rw [mul_pow,Real.sq_sqrt p.W.le]; exact p.residual h f) p.rootB
  have a1 := mul_le_mul_of_nonneg_left p.one_signal p.z.x.le
  have a2 := mul_le_mul_of_nonneg_left (p.second_signal h.pos) p.z.x.le
  have c := mul_le_mul_of_nonneg_right (p.gain h) v0.le
  have b := mul_le_mul_of_nonneg_left c (mul_pos x0 q0).le
  rw [sub_mul,mul_sub] at b
  have w : R r*v.Q*(omegaR m r/R r*(1-v.bar/v.Q)*v.u) =
      omegaR m r*(v.Q-v.bar)*v.u := by field_simp
  have e (x : ℝ) : R r*v.Q*(xParam m/(R r*v.Q)*x*v.u) = xParam m*x*v.u := by field_simp
  apply le_of_mul_le_mul_left _ (mul_pos x0 q0)
  rw [w,e] at b
  simp only [div_eq_mul_inv] at a1 a2 b t
  linarith only [a1,a2,b,t]

theorem boost {s : Boost ℝ} (k : Observed m r v a)
    (t : Ready d b w u s) (f : u*(R r*v.w) ≤ a.V r) : s.nu*(R r*v.w) ≤ a.V r := by
  rcases t.raise with l|l
  · exact (mul_le_mul_of_nonneg_right l p.nw.le).trans f
  have e := k.boost t.step.gamma.le (p.signal k t.step f)
  have a0 := (mul_nonneg t.step.v p.nw.le).trans f
  have y := mul_le_mul_of_nonneg_right (sub_le_sub_left p.f.1 1) a0
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (p.t.LU.trans_lt p.t.W))
  linarith only [mul_le_mul_of_nonneg_right l p.nw.le,e,y]

end Boxed

theorem floor_ok {i l : ℕ} {d : Rank Wire} {b : Slab Wire} {w : Rates Wire}
    {v : Report} {a : Experiment l n} {u : Wire} {q : Quota Wire} {ss : List (Boost Wire)}
    (p : Boxed i m r d.read b.read w.read v) (k : Observed m r v a)
    (t : route d b w u q ss = true)
    (f : u.value*(R r*v.w) ≤ a.V r) : q.nu.value*(R r*v.w) ≤ a.V r := by
  induction ss generalizing u with
  | nil =>
    have l : q.nu.value ≤ u.value := (weak q.nu u).sound t
    exact (mul_le_mul_of_nonneg_right l p.nw.le).trans f
  | cons s ss ih =>
    rw [route,Bool.and_eq_true] at t
    exact ih t.2 (p.boost k (ready t.1) f)

namespace Boxed

end Boxed

end Test

#print axioms Test.Boxed.gain
#print axioms Test.Boxed.signal
#print axioms Test.Boxed.boost
end Erdos1020.Slice.Traces.Outer
