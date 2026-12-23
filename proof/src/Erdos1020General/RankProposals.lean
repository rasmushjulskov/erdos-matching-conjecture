import Erdos1020General.RankRanges

/-! Endpoint tests for the two prices and the four costs. The price knots have separate checks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test

def Plan.read (z : Plan Wire) : Plan ℝ :=
  ⟨z.S.value,z.Q.value,z.p.value,z.q.value,z.bump.value,z.vc.value,
   z.K.value,z.top.value⟩

def Expenses.read (z : Expenses Wire) : Expenses ℝ :=
  ⟨z.a.value,z.b.value,z.u.value,z.j.value⟩

def Design.read (z : Design Wire) : Design ℝ :=
  ⟨z.d.read,z.rt.read,z.s.read,z.w.read⟩

namespace Test

structure Nonnegative (z : Design ℝ) : Prop where
  s0 : 0 ≤ z.d.S
  q0 : 0 ≤ z.d.Q
  p0 : 0 ≤ z.d.p
  pq : z.d.p ≤ z.d.q
  dn : 0 ≤ z.d.bump
  vc0 : 0 ≤ z.d.vc
  k0 : 0 ≤ z.d.K
  endpt : z.d.bump*(z.d.top-z.d.vc) ≤ (z.d.q-z.d.p)*z.d.top

open scoped Arithmetic in
def checkNonnegative (z : Design Wire) : Check :=
  (0 ≤ₒ z.d.S) &&ₒ
  (0 ≤ₒ z.d.Q) &&ₒ
  (0 ≤ₒ z.d.p) &&ₒ
  (z.d.p ≤ₒ z.d.q) &&ₒ
  (0 ≤ₒ z.d.bump) &&ₒ
  (0 ≤ₒ z.d.vc) &&ₒ
  (0 ≤ₒ z.d.K) &&ₒ
  (z.d.bump*(z.d.top-z.d.vc) ≤ₒ (z.d.q-z.d.p)*z.d.top)

set_option maxHeartbeats 1500000 in
theorem Nonnegative.sound (z : Design Wire) (a : (checkNonnegative z).claim) :
    Nonnegative z.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

structure FinalPrices (g : Gauge ℝ) (b : Panel ℝ) (z : Design ℝ) : Prop where
  s : (1+1/96)*(1+(1/96)^2-(1-g.U)*(1-b.hu)) ≤ z.d.S
  q : z.d.S-g.f*(13/50) ≤ z.d.Q
  low : z.d.p*z.d.S ≤ g.z
  high : z.d.q*z.d.Q ≤ g.z
  cap : z.d.Q*(1-b.hl) ≤ g.b*z.d.vc
  first : g.B*(z.d.K+z.d.bump*z.d.vc) ≤ (1-g.B)*b.el
  last : (z.d.p+z.d.bump)*b.hu ≤ g.b
  top : z.d.top = b.M

open scoped Arithmetic in
def checkFinalPrices (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) : Check :=
  ((1+1/96)*(1+sqr (1/96)-(1-g.U)*(1-b.hu)) ≤ₒ z.d.S) &&ₒ
  (z.d.S-g.f*(13/50) ≤ₒ z.d.Q) &&ₒ
  (z.d.p*z.d.S ≤ₒ g.z) &&ₒ
  (z.d.q*z.d.Q ≤ₒ g.z) &&ₒ
  (z.d.Q*(1-b.hl) ≤ₒ g.b*z.d.vc) &&ₒ
  (g.B*(z.d.K+z.d.bump*z.d.vc) ≤ₒ (1-g.B)*b.el) &&ₒ
  ((z.d.p+z.d.bump)*b.hu ≤ₒ g.b) &&ₒ
  (z.d.top =ₒ b.M)

set_option maxHeartbeats 1500000 in
theorem FinalPrices.sound (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) (a : (checkFinalPrices g b z).claim) :
    FinalPrices g.read b.read z.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

structure Steps (g : Gauge ℝ) (b : Panel ℝ) (z : Design ℝ) : Prop where
  c : (1+(1/96)^2)*(1-(1-g.U)*g.E) ≤ z.rt.c*(1-1/96)
  h : g.U ≤ z.rt.h*(1-1/96)
  m : z.rt.m = b.M
  rate : z.rt.g ≤ 1-g.U
  cut0 : g.U*z.rt.a ≤ z.d.K
  cut1 : g.U*z.s.z ≤ z.d.K+(z.d.p+z.d.bump)*b.M

open scoped Arithmetic in
def checkSteps (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) : Check :=
  ((1+sqr (1/96))*(1-(1-g.U)*g.E) ≤ₒ z.rt.c*(1-1/96)) &&ₒ
  (g.U ≤ₒ z.rt.h*(1-1/96)) &&ₒ
  (z.rt.m =ₒ b.M) &&ₒ
  (z.rt.g ≤ₒ 1-g.U) &&ₒ
  (g.U*z.rt.a ≤ₒ z.d.K) &&ₒ
  (g.U*z.s.z ≤ₒ z.d.K+(z.d.p+z.d.bump)*b.M)

set_option maxHeartbeats 1500000 in
theorem Steps.sound (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) (a : (checkSteps g b z).claim) :
    Steps g.read b.read z.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5⟩

structure Budget (g : Gauge ℝ) (b : Panel ℝ) (z : Design ℝ) : Prop where
  a : 0 ≤ z.w.a
  b0 : 0 ≤ z.w.b
  first : g.U/g.d*(b.M*((g.a)^2-b.M)) ≤ (z.w.a)^2
  second : b.M*(b.M+(1/96)^2*b.D) ≤ (z.w.b)^2
  j : 0 < z.w.j
  width : 1/96*((g.sig)^2*g.cap) ≤ 4*z.w.j
  depth : (g.sig)^2*g.cap*(z.d.K+(z.d.p+z.d.bump)*b.M) ≤ 4*(z.w.j)^2
  u : b.eh*(1-b.el)+g.c*b.w ≤ z.w.u

open scoped Arithmetic in
def checkBudget (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) : Check :=
  (0 ≤ₒ z.w.a) &&ₒ
  (0 ≤ₒ z.w.b) &&ₒ
  (g.U/g.d*(b.M*(sqr (g.a)-b.M)) ≤ₒ sqr (z.w.a)) &&ₒ
  (b.M*(b.M+sqr (1/96)*b.D) ≤ₒ sqr (z.w.b)) &&ₒ
  (0 <ₒ z.w.j) &&ₒ
  (1/96*(sqr (g.sig)*g.cap) ≤ₒ 4*z.w.j) &&ₒ
  (sqr (g.sig)*g.cap*(z.d.K+(z.d.p+z.d.bump)*b.M) ≤ₒ 4*sqr (z.w.j)) &&ₒ
  (b.eh*(1-b.el)+g.c*b.w ≤ₒ z.w.u)

set_option maxHeartbeats 1500000 in
theorem Budget.sound (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) (a : (checkBudget g b z).claim) :
    Budget g.read b.read z.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

end Test

#print axioms Test.Nonnegative.sound
#print axioms Test.FinalPrices.sound
#print axioms Test.Steps.sound
#print axioms Test.Budget.sound
end Erdos1020.Slice.Traces.Low
