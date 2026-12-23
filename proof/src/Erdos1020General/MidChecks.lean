import Erdos1020General.MidReach

/-! Checks for the noise norms, the mixed cost, the clipped test and the final finite-slice gain. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc

structure Roots (κ : ℕ) (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (y : Root ℝ) (q : Quota ℝ) : Prop where
  G : 0 < y.G
  gamma : 0 < y.gamma
  res : w.cost-d.om*w.q^2*d.R*q.nu ≤ y.G^2
  zz : 0 < y.zz
  z : 0 < y.z₀
  v : 0 < y.v
  h : 0 < y.h
  h2 : 0 < y.h₂
  a : 0 ≤ y.a
  va : y.v ≤ d.R*q.nu
  h0 : y.h^2 ≤ y.v
  h1 : 2 ≤ y.h₂^2
  a0 : w.c*b.W ≤ y.a^2
  tail : y.G ≤ y.zz*(d.om*w.q)
  norm : y.zz^2+(w.sb/w.q)^2/b.L ≤ y.z₀^2
  eps : 1/(κ:ℝ)*(w.sb/w.q/b.L+y.z₀/w.A)/d.R ≤ q.eps
  eta : 1/(κ:ℝ)*(y.z₀+y.zz*y.h₂)/(2*y.h)+(1/(κ:ℝ))^2*y.zz^2/(2*y.v) ≤ y.eta
  err : 1/(κ:ℝ)*(q.lam+q.beta)*y.a*y.z₀^2/(2*y.v) ≤ q.err

open scoped Arithmetic in
def checkRoots (κ : ℕ) (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (y : Root Wire)
    (q : Quota Wire) : Check :=
  (0 <ₒ y.G) &&ₒ
  (0 <ₒ y.gamma) &&ₒ
  (w.cost-d.om*sqr w.q*d.R*q.nu ≤ₒ sqr y.G) &&ₒ
  (0 <ₒ y.zz) &&ₒ
  (0 <ₒ y.z₀) &&ₒ
  (0 <ₒ y.v) &&ₒ
  (0 <ₒ y.h) &&ₒ
  (0 <ₒ y.h₂) &&ₒ
  (0 ≤ₒ y.a) &&ₒ
  (y.v ≤ₒ d.R*q.nu) &&ₒ
  (sqr y.h ≤ₒ y.v) &&ₒ
  (2 ≤ₒ sqr y.h₂) &&ₒ
  (w.c*b.W ≤ₒ sqr y.a) &&ₒ
  (y.G ≤ₒ y.zz*(d.om*w.q)) &&ₒ
  (sqr y.zz+sqr (w.sb/w.q)/b.L ≤ₒ sqr y.z₀) &&ₒ
  (1/number κ*(w.sb/w.q/b.L+y.z₀/w.A)/d.R ≤ₒ q.eps) &&ₒ
  (1/number κ*(y.z₀+y.zz*y.h₂)/(2*y.h)+sqr (1/number κ)*sqr y.zz/(2*y.v) ≤ₒ y.eta) &&ₒ
  (1/number κ*(q.lam+q.beta)*y.a*sqr y.z₀/(2*y.v) ≤ₒ q.err)

abbrev rootRead (y : Root Wire) : Root ℝ := rootMap Link.value y

set_option maxHeartbeats 1500000 in
theorem Roots.sound {κ : ℕ} {d : Rank Wire} {b : Slab Wire} {w : Rates Wire} {y : Root Wire}
    {q : Quota Wire} (a : (checkRoots κ d b w y q).claim) :
    Roots κ d.read b.read w.read (rootRead y) (values q) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩

structure Final (κ : ℕ) (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (y : Root ℝ) (q : Quota ℝ) : Prop where
  scale : d.U*b.W ≤ q.b
  f : 1+1/(κ:ℝ) ≤ q.f
  d0 : q.d0 ≤ y.gamma*w.c
  mass : w.c*b.W ≤ q.mass
  lt : w.c*b.W < 1
  cap : 0 < q.cap
  top : w.roof ≤ q.cap*q.d0
  lam : 1/(1-1/(κ:ℝ)/d.R) ≤ q.lam
  label : 1/(1-1/(κ:ℝ)/d.R) ≤ q.Z ∨
    d.fr*((1+1/(κ:ℝ))*d.zf*b.S*b.W+1/(κ:ℝ)*(1/(κ:ℝ)*w.sb)/d.R)/w.q ≤ q.Z
  extra : q.extra*q.Z ≤ q.d0*(d.R*b.L)*((1-d.U)/d.U)
  beta : q.beta*(1-w.c*b.L) ≤ d.R*y.gamma*w.c*b.L

open scoped Arithmetic in
def checkFinal (κ : ℕ) (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (y : Root Wire)
    (q : Quota Wire) : Check :=
  (d.U*b.W ≤ₒ q.b) &&ₒ
  (1+1/number κ ≤ₒ q.f) &&ₒ
  (q.d0 ≤ₒ y.gamma*w.c) &&ₒ
  (w.c*b.W ≤ₒ q.mass) &&ₒ
  (w.c*b.W <ₒ 1) &&ₒ
  (0 <ₒ q.cap) &&ₒ
  (w.roof ≤ₒ q.cap*q.d0) &&ₒ
  (1/(1-1/number κ/d.R) ≤ₒ q.lam) &&ₒ
  (1/(1-1/number κ/d.R) ≤ₒ q.Z ||ₒ
    d.fr*((1+1/number κ)*d.zf*b.S*b.W+1/number κ*(1/number κ*w.sb)/d.R)/w.q ≤ₒ q.Z) &&ₒ
  (q.extra*q.Z ≤ₒ q.d0*(d.R*b.L)*((1-d.U)/d.U)) &&ₒ
  (q.beta*(1-w.c*b.L) ≤ₒ d.R*y.gamma*w.c*b.L)

set_option maxHeartbeats 1500000 in
theorem Final.sound {κ : ℕ} {d : Rank Wire} {b : Slab Wire} {w : Rates Wire} {y : Root Wire}
    {q : Quota Wire} (a : (checkFinal κ d b w y q).claim) :
    Final κ d.read b.read w.read (rootRead y) (values q) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

structure Prepared (κ : ℕ) (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (y : Root ℝ)
    (q : Quota ℝ) : Prop where
  h : Proper q
  u : Roots κ d b w y q
  k : Final κ d b w y q

#print axioms Roots.sound
#print axioms Final.sound
end Erdos1020.Slice.Traces.Outer.Test.Mid
