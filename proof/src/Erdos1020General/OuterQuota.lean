import Erdos1020General.OuterRamp

/-! The scalar interface for the last part of the proof. A zero upper bound on the ratio means that no such bound is needed. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

structure Quota (α : Type) where
  nu : α
  d0 : α
  eps : α
  beta : α
  err : α
  lam : α
  Z : α
  extra : α
  f : α
  mass : α
  b : α
  cap : α

structure Values where
  d : ℝ
  T : ℝ
  z : ℝ
  j : ℝ
  A : ℝ
  B : ℝ

structure Proper (q : Quota ℝ) : Prop where
  nu : 0 < q.nu
  eps : 0 ≤ q.eps
  ge : q.eps < q.d0
  beta : 0 ≤ q.beta
  f : 0 < q.f
  Z : 0 < q.Z
  lam : q.Z ≤ q.lam
  finite : 0 ≤ q.extra
  b : 0 < q.b

def Quota.slope (q : Quota ℝ) (g α : ℝ) :=
  α*((1-g)-q.f*(q.mass+α))/q.b

structure Possible (q : Quota ℝ) (P g : ℝ) (w : Values) : Prop where
  P0 : 0 ≤ P
  g0 : 0 ≤ g
  d : q.d0 ≤ w.d
  T : 0 < w.T
  height : q.nu ≤ w.d*w.T
  cap : q.cap = 0 ∨ w.T ≤ q.cap
  z : 0 < w.z
  site : w.z ≤ q.Z
  j : 0 ≤ w.j
  price : w.j ≤ q.lam-w.z
  mass : 1-g ≤ w.A
  upper : w.d-q.eps ≤ P*(g*w.T+w.j)
  cubic : w.A^2*w.T*(1+q.extra)+w.B ≤ 2*q.f*q.b*w.d+q.f*w.z*w.A
  mixed : q.beta*w.j/w.T-q.err ≤ w.B
  ramp : ∀ α : ℝ, 0 < α → w.z ≤ α*w.T → q.d0+q.slope g α*w.T ≤ w.d

variable {l : ℕ}

namespace Experiment

def unit (r : ℕ) (v : Report) := R r*v.w

def normalized (b : Experiment l n) (r : ℕ) (v : Report) (z : ℝ) : Values :=
  ⟨b.value r/unit r v,b.V r/b.value r,z,b.paid r/b.value r,b.first r/b.V r,b.mixed r/b.V r⟩

structure Calibrated (m r : ℕ) (v : Report) (b : Experiment l n) (q : Quota ℝ)
    (j : Row n → ℝ) (P g : ℝ) : Prop where
  h : Observed m r v b
  t : Portion r b j
  proper : Proper q
  scale : 0 < unit r v ∧ unit r v ≤ q.b
  low : q.nu*unit r v ≤ b.V r
  high : q.cap = 0 ∨ b.V r ≤ q.cap*(q.d0*unit r v) ∧ 0 < q.cap
  d : q.d0*unit r v ≤ ip (r-1) (lin b.a) j
  thin : mean (r-1) j ≤ q.mass
  label : ∀ i, b.a i ≤ q.Z
  ceiling : lambda m r ≤ q.lam
  rank : inflation n (r-1) ≤ q.f
  size : Clip.ell n (r-1) ≤ q.f
  finite : q.extra*(((r-1:ℕ):ℝ)*q.Z) ≤ q.d0*unit r v
  budget : v.p ≤ P*unit r v
  probs : 0 ≤ v.p ∧ 0 ≤ g ∧ 0 ≤ P ∧ g ≤ 1
  first : b.V r-b.first r ≤ g*b.V r
  second : b.value r^2 - q.eps*unit r v*b.value r ≤ v.p*(b.V r-b.first r+b.paid r)
  mixed : q.beta*b.paid r-q.err*b.V r ≤ b.mixed r

end Experiment

#print axioms Quota.slope
#print axioms Experiment.normalized
#print axioms Possible
#print axioms Experiment.Calibrated
end Erdos1020.Slice.Traces.Outer
