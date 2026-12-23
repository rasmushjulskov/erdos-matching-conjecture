import Erdos1020General.PeakGlobal

/-! Exact tests for the two Cauchy terms and the maximum of the scalar quadratic. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

structure Top (α : Type) where
  D : α
  T : α
  W : α
  e : α
  K : α
  M : α

def Top.read (z : Top Wire) : Top ℝ :=
  ⟨z.D.value,z.T.value,z.W.value,z.e.value,z.K.value,z.M.value⟩

structure Limits (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (t : Top ℝ) : Prop where
  D0 : 0 ≤ t.D
  co : 0 ≤ g.a+(1/96)^2*(1/96)^2-b.π
  D : (g.a+(1/96)^2*(1/96)^2-b.π)*(1-b.el)-1 ≤ t.D
  tp : 0 ≤ t.T
  wp : 0 ≤ t.W
  T : (1-b.el)*(b.eh-b.π)*t.D ≤ (t.T)^2
  W : (1-b.el)*(b.eh-b.π) ≤ (t.W)^2
  e : 0 ≤ g.a-1-2*g.a*t.e
  pick : t.e = b.eh ∨ g.a-1-2*g.a*t.e = 0
  kp : 0 ≤ t.K
  K : (1+(1/96)^2)*t.T+g.a*(g.a)^2/(2*(1479/1250))*t.W+1/96*(t.D+(z.Z)^2)/(4*g.b)+g.c*t.D-z.Z₀*(1-b.eh) ≤ t.K
  one : 1 ≤ t.M
  M : (1+g.a*t.e)*(1-t.e)+1/96*t.K+(1/96)^2 ≤ t.M

open scoped Arithmetic in
def checkLimits (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (t : Top Wire) : Check :=
  (0 ≤ₒ t.D) &&ₒ
  (0 ≤ₒ g.a+sqr (1/96)*sqr (1/96)-b.π) &&ₒ
  ((g.a+sqr (1/96)*sqr (1/96)-b.π)*(1-b.el)-1 ≤ₒ t.D) &&ₒ
  (0 ≤ₒ t.T) &&ₒ
  (0 ≤ₒ t.W) &&ₒ
  ((1-b.el)*(b.eh-b.π)*t.D ≤ₒ sqr (t.T)) &&ₒ
  ((1-b.el)*(b.eh-b.π) ≤ₒ sqr (t.W)) &&ₒ
  (0 ≤ₒ g.a-1-2*g.a*t.e) &&ₒ
  (t.e =ₒ b.eh ||ₒ g.a-1-2*g.a*t.e =ₒ 0) &&ₒ
  (0 ≤ₒ t.K) &&ₒ
  ((1+sqr (1/96))*t.T+g.a*sqr (g.a)/(2*(1479/1250))*t.W+1/96*(t.D+sqr (z.Z))/(4*g.b)+g.c*t.D-z.Z₀*(1-b.eh) ≤ₒ t.K) &&ₒ
  (1 ≤ₒ t.M) &&ₒ
  ((1+g.a*t.e)*(1-t.e)+1/96*t.K+sqr (1/96) ≤ₒ t.M)

set_option maxHeartbeats 1500000 in
theorem Limits.sound (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (t : Top Wire) (input : (checkLimits g z b t).claim) :
    Limits g.read z.read b.read t.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := input
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩


structure UpperCase (i m r : ℕ) (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (t : Top ℝ)
    (M T : Row n) (G : Family n) (H : Row n → ℝ) : Prop where
  d : Block i m r g z b M T G H
  c : Limits g z b t
  h : 1 ≤ energy m r G H

end Test

#print axioms Test.Limits.sound
end Erdos1020.Slice.Traces.Peak
