import Erdos1020General.MidRoots

/-! Each step uses only the values proved before it. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc
variable {κ n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

/-- Proved lower bounds for the variance and the correlation. -/
structure State (r : ℕ) {l n : ℕ} (v : Report) (a : Experiment l n) (u g : ℝ) : Prop where
  V : u*(R r*v.w) ≤ a.V r
  Y : g = 0 ∨ 0 < g ∧ g*v.u ≤ a.Y

namespace Boxed
variable {i l : ℕ} {d : Rank ℝ} {b : Slab ℝ} {w : Rates ℝ} {v : Report}
  {a : Experiment l n} (p : Boxed κ i m r d b w v)
include p

variable {u g : ℝ} {s : Step ℝ}

theorem gain (h : Pulse κ d b w u g s) :
    s.gamma ≤ omegaR m r/R r*(1-v.bar/v.Q)-xParam m/(R r*v.Q)*
      (d.xi*w.M/(4*d.T₀)+s.B*(s.G+1/(κ:ℝ)*d.xi/(2*w.A))/d.om) := by
  have t := p.z.p.T₀
  have o := p.z.e.om
  have x := p.z.p.xi
  have l := p.t.M
  have f := h.B
  have v := h.pos
  have b := p.t.A
  have k := p.z.k0
  exact h.gain.trans (sub_le_sub p.main_signal
    (mul_le_mul_of_nonneg_right p.scaled_cost (by positivity)))

/-- The part of the linear energy forced by the state. -/
theorem forced (k : Observed m r v a) (f : State r v a u g)
    (top : a.V r ≤ w.roof*(R r*v.w)) :
    g^2*v.u^2/(w.roof*v.w) ≤ 0 ∨
      0 < a.V r ∧ g^2*v.u^2/(w.roof*v.w)*a.V r ≤ R r*a.Y^2 := by
  rcases f.Y with h|⟨h,y⟩
  · left; rw [h]; simp
  right
  have x := p.W
  have z := p.t.roof
  have o := p.z.R0
  have e := k.boost h.le y
  have pos : 0 < a.V r := by
    by_contra! c
    have t : 0 < R r*v.w*g^2 := by positivity
    linarith only [t,e,mul_nonneg (sub_nonneg.mpr p.lt.le) (neg_nonneg.mpr c)]
  refine ⟨pos,?_⟩
  have q := pow_le_pow_left₀ (mul_pos h p.U).le y 2
  calc
    _ ≤ g^2*v.u^2/(w.roof*v.w)*(w.roof*(R r*v.w)) :=
      mul_le_mul_of_nonneg_left top (by positivity)
    _ = R r*(g*v.u)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left q o.le

theorem signal (k : Observed m r v a) (e : Sharp m r v a) (h : Pulse κ d b w u g s)
    (f : State r v a u g) (top : a.V r ≤ w.roof*(R r*v.w)) : s.gamma*v.u ≤ a.Y := by
  have r0 := p.sqrt
  have q0 := p.Q
  have v0 := p.U
  have x0 := p.z.R0
  have o0 := p.z.o
  have t := e (mul_nonneg h.pos.le r0.le)
    (div_nonneg (mul_nonneg h.B v0.le) r0.le)
    (by rw [mul_pow,Real.sq_sqrt p.W.le]; exact p.residual h.v h.res f.V)
    (p.forced k f top) (p.rootB h.front)
  have a1 := mul_le_mul_of_nonneg_left p.one_signal p.z.x.le
  have a2 := mul_le_mul_of_nonneg_left (p.second_signal h.pos h.B) p.z.x.le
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

theorem advance (k : Observed m r v a) (e : Sharp m r v a) (h : Pulse κ d b w u g s)
    (f : State r v a u g) (top : a.V r ≤ w.roof*(R r*v.w)) :
    State r v a s.nu s.gamma := by
  have y := p.signal k e h f top
  refine ⟨?_,Or.inr ⟨h.gamma,y⟩⟩
  rcases h.raise with l|l
  · exact (mul_le_mul_of_nonneg_right l p.nw.le).trans f.V
  have t := k.boost h.gamma.le y
  have a0 := (mul_nonneg h.v p.nw.le).trans f.V
  have y := mul_le_mul_of_nonneg_right (sub_le_sub_left p.f.1 1) a0
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (p.t.LU.trans_lt p.t.W))
  linarith only [mul_le_mul_of_nonneg_right l p.nw.le,t,y]

end Boxed

theorem follow {i l : ℕ} {d : Rank Wire} {b : Slab Wire} {w : Rates Wire}
    {v : Report} {a : Experiment l n} {u g : Wire} {last : Wire → Wire → Check}
    {ss : List (Step ℕ)} (p : Boxed κ i m r d.read b.read w.read v) (k : Observed m r v a)
    (e : Sharp m r v a) (top : a.V r ≤ w.read.roof*(R r*v.w))
    (t : route κ d b w last u g ss = true) (f : State r v a u.value g.value) :
    ∃ x y : Wire, State r v a x.value y.value ∧ (last x y).claim := by
  induction ss generalizing u g with
  | nil => exact ⟨u,g,f,(last u g).sound t⟩
  | cons s ss ih =>
    rw [route,Bool.and_eq_true] at t
    exact ih t.2 (p.advance k e (Pulse.sound t.1) f top)

#print axioms Boxed.gain
#print axioms Boxed.forced
#print axioms Boxed.signal
#print axioms Boxed.advance
#print axioms follow
end Erdos1020.Slice.Traces.Outer.Test.Mid
