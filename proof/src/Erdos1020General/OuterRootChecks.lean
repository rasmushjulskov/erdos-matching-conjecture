import Erdos1020General.OuterReach

/-! Checks for the two noise norms, the mixed cost, the clipped test, and the final finite-slice gain. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

structure Roots (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (y : Root ℝ) (q : Quota ℝ) : Prop where
  zz : 0 < y.zz
  z : 0 < y.z₀
  v : 0 < y.v
  h : 0 < y.h
  h2 : 0 < y.h₂
  a : 0 ≤ y.a
  va : y.v ≤ d.R*q.nu
  h0 : (y.h)^2 ≤ y.v
  h1 : 2 ≤ (y.h₂)^2
  a0 : w.c*b.W ≤ (y.a)^2
  tail : y.G ≤ y.zz*(d.om*w.q)
  norm : (y.zz)^2+(w.sb/w.q)^2/b.L ≤ (y.z₀)^2
  eps : 1/96*(w.sb/w.q/b.L+y.z₀/w.A)/d.R ≤ q.eps
  eta : 1/96*w.top+1/96*(y.z₀+y.zz*y.h₂)/(2*y.h)+(1/96)^2*(y.zz)^2/(2*y.v) ≤ y.eta
  err : 1/96*(q.lam+q.beta)*y.a*(y.z₀)^2/(2*y.v) ≤ q.err

open scoped Arithmetic in
def checkRoots (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (y : Root Wire) (q : Quota Wire) : Check :=
  (0 <ₒ y.zz) &&ₒ
  (0 <ₒ y.z₀) &&ₒ
  (0 <ₒ y.v) &&ₒ
  (0 <ₒ y.h) &&ₒ
  (0 <ₒ y.h₂) &&ₒ
  (0 ≤ₒ y.a) &&ₒ
  (y.v ≤ₒ d.R*q.nu) &&ₒ
  (sqr (y.h) ≤ₒ y.v) &&ₒ
  (2 ≤ₒ sqr (y.h₂)) &&ₒ
  (w.c*b.W ≤ₒ sqr (y.a)) &&ₒ
  (y.G ≤ₒ y.zz*(d.om*w.q)) &&ₒ
  (sqr (y.zz)+sqr (w.sb/w.q)/b.L ≤ₒ sqr (y.z₀)) &&ₒ
  (1/96*(w.sb/w.q/b.L+y.z₀/w.A)/d.R ≤ₒ q.eps) &&ₒ
  (1/96*w.top+1/96*(y.z₀+y.zz*y.h₂)/(2*y.h)+sqr (1/96)*sqr (y.zz)/(2*y.v) ≤ₒ y.eta) &&ₒ
  (1/96*(q.lam+q.beta)*y.a*sqr (y.z₀)/(2*y.v) ≤ₒ q.err)

set_option maxHeartbeats 1500000 in
theorem Roots.sound (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (y : Root Wire) (q : Quota Wire) (a : (checkRoots d b w y q).claim) :
    Roots d.read b.read w.read y.read (values q) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩

structure Final (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (y : Root ℝ) (q : Quota ℝ) : Prop where
  scale : d.U*b.W ≤ q.b
  f : 1+1/96 ≤ q.f
  d0 : q.d0 ≤ y.gamma*w.c
  mass : w.c*b.W ≤ q.mass
  lt : w.c*b.W < 1
  cap : (q.cap = 0 ∧ b.hi = 0) ∨ (0 < q.cap ∧ 0 < b.hi ∧ b.hi ≤ q.cap*q.d0)
  lam : 1/(1-1/96/d.R) ≤ q.lam
  label : 1/(1-1/96/d.R) ≤ q.Z ∨ d.fr*((1+1/96)*d.zf*b.S*b.W+1/96*(1/96*w.sb)/d.R)/w.q ≤ q.Z
  extra : q.extra*q.Z ≤ q.d0*(d.R*b.L)*((1-d.U)/d.U)
  beta : q.beta*(1-w.c*b.L) ≤ d.R*y.gamma*w.c*b.L

open scoped Arithmetic in
def checkFinal (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (y : Root Wire) (q : Quota Wire) : Check :=
  (d.U*b.W ≤ₒ q.b) &&ₒ
  (1+1/96 ≤ₒ q.f) &&ₒ
  (q.d0 ≤ₒ y.gamma*w.c) &&ₒ
  (w.c*b.W ≤ₒ q.mass) &&ₒ
  (w.c*b.W <ₒ 1) &&ₒ
  ((q.cap =ₒ 0 &&ₒ b.hi =ₒ 0) ||ₒ (0 <ₒ q.cap &&ₒ 0 <ₒ b.hi &&ₒ b.hi ≤ₒ q.cap*q.d0)) &&ₒ
  (1/(1-1/96/d.R) ≤ₒ q.lam) &&ₒ
  (1/(1-1/96/d.R) ≤ₒ q.Z ||ₒ d.fr*((1+1/96)*d.zf*b.S*b.W+1/96*(1/96*w.sb)/d.R)/w.q ≤ₒ q.Z) &&ₒ
  (q.extra*q.Z ≤ₒ q.d0*(d.R*b.L)*((1-d.U)/d.U)) &&ₒ
  (q.beta*(1-w.c*b.L) ≤ₒ d.R*y.gamma*w.c*b.L)

set_option maxHeartbeats 1500000 in
theorem Final.sound (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (y : Root Wire) (q : Quota Wire) (a : (checkFinal d b w y q).claim) :
    Final d.read b.read w.read y.read (values q) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

def calibrate (e : Entry) : Check :=
  checkSigns e.b e.w &&ₒ checkInitial e.d e.b e.w &&ₒ
  checkProper e.q &&ₒ checkRoots e.d e.b e.w e.y e.q &&ₒ
  checkFinal e.d e.b e.w e.y e.q &&ₒ checkPulse e.d e.w e.q.nu e.y.G e.y.gamma

def inputs (e : Entry) : Bool :=
  (calibrate e).code && route e.d e.b e.w e.b.lo e.q e.f

structure Prepared (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (y : Root ℝ)
    (q : Quota ℝ) : Prop where
  t : Signs b w
  j : Initial d b w
  h : Proper q
  u : Roots d b w y q
  k : Final d b w y q
  a : Pulse d w q.nu y.G y.gamma

theorem prepared {e : Entry} (h : inputs e = true) :
    Prepared e.d.read e.b.read e.w.read e.y.read (values e.q) := by
  rw [inputs,Bool.and_eq_true] at h
  obtain ⟨t,j,u,a,k,l⟩ := (calibrate e).sound h.1
  exact ⟨Signs.sound _ _ t, Initial.sound _ _ _ j, proper u,
    Roots.sound _ _ _ _ _ a, Final.sound _ _ _ _ _ k, Pulse.sound _ _ _ _ _ l⟩

end Test

#print axioms Test.Roots.sound
#print axioms Test.Final.sound
#print axioms Test.prepared
end Erdos1020.Slice.Traces.Outer
