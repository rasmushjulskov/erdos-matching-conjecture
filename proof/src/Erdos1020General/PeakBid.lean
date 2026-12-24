import Erdos1020General.PeakWindow

/-! Scalar proposals for the variance charge and the joint lower price. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

structure Bid (α : Type) where
  s : α
  L : α
  V : α
  D : α
  G : α
  r : α
  H : α
  a : α
  J : α
  K : α
  k : α
  w : α
  m₀ : α
  m₁ : α
  t₀ : α
  t₁ : α

def Bid.read (z : Bid Wire) : Bid ℝ :=
  ⟨z.s.value,z.L.value,z.V.value,z.D.value,z.G.value,z.r.value,
   z.H.value,z.a.value,z.J.value,z.K.value,z.k.value,z.w.value,
   z.m₀.value,z.m₁.value,z.t₀.value,z.t₁.value⟩

structure Price (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (a : Bid ℝ) : Prop where
  s0 : 1/96*z.Z < a.s
  su : a.s < b.S
  L0 : 0 < a.L
  L1 : b.S < g.R*a.L
  Vp : 0 < a.V
  Vl : a.V ≤ a.L*(1-b.eh)
  Dp : 0 < a.D
  Dl : g.a+(1/96)^2*(1/96)^2-b.π-a.L ≤ a.D
  Gp : 0 < a.G
  Gp1 : (1+1/96*g.c)^2*z.N/(g.d)^2+z.f*(1/96)^2*(g.c)^2*(1+(1/96)^2-a.s)/(g.b*g.R*g.d*a.V) ≤ a.G
  rp : 0 < a.r
  rt : (1061/1000+1/96)^2*(1/96)^2*z.dc*a.D ≤ (a.r)^2*a.L
  Ht : (a.H-b.S+1/96*z.Z)^2 ≤ 4*((1-g.B)/g.B)*a.G*a.V
  Hp : b.S-a.s < a.H

open scoped Arithmetic in
def checkPrice (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (a : Bid Wire) : Check :=
  (1/96*z.Z <ₒ a.s) &&ₒ
  (a.s <ₒ b.S) &&ₒ
  (0 <ₒ a.L) &&ₒ
  (b.S <ₒ g.R*a.L) &&ₒ
  (0 <ₒ a.V) &&ₒ
  (a.V ≤ₒ a.L*(1-b.eh)) &&ₒ
  (0 <ₒ a.D) &&ₒ
  (g.a+sqr (1/96)*sqr (1/96)-b.π-a.L ≤ₒ a.D) &&ₒ
  (0 <ₒ a.G) &&ₒ
  (sqr (1+1/96*g.c)*z.N/sqr (g.d)+z.f*sqr (1/96)*sqr (g.c)*(1+sqr (1/96)-a.s)/(g.b*g.R*g.d*a.V) ≤ₒ a.G) &&ₒ
  (0 <ₒ a.r) &&ₒ
  (sqr (1061/1000+1/96)*sqr (1/96)*z.dc*a.D ≤ₒ sqr (a.r)*a.L) &&ₒ
  (sqr (a.H-b.S+1/96*z.Z) ≤ₒ 4*((1-g.B)/g.B)*a.G*a.V) &&ₒ
  (b.S-a.s <ₒ a.H)

set_option maxHeartbeats 1500000 in
theorem Price.sound (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (a : Bid Wire) (input : (checkPrice g z b a).claim) :
    Price g.read z.read b.read a.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := input
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩

structure Rebate (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (a : Bid ℝ) : Prop where
  ap : 0 ≤ a.a
  asq : a.D*(b.eh-b.π) ≤ (a.a)^2
  jp : 0 ≤ a.J
  jl : g.c/2*((1+1/96)*a.a+(1/96*z.Z+(1/96)^2)*b.eh) ≤ a.J
  Kl : a.K ≤ z.Z₀*(1-z.y*b.eh)-g.U*(1+1/96*g.c)*(1+(1/96)^2)*a.J
  Kz : a.K ≤ z.Z₀
  kp : 0 < a.k
  kl : a.k ≤ a.K-1/96*g.c*(1-2*z.Y)*b.S/g.d
  wp : 0 < a.w
  wl : (g.c)^2*(1+(1/96)^2-b.S)/g.b+z.dc*(1-b.eh)*a.D ≤ (a.w)^2
  mp : 0 < a.m₀
  mq : 0 < a.m₁
  m0 : a.m₀*a.L ≤ g.b*(g.R*a.L-b.S)
  mx : a.m₀*a.L+1/96*(a.w/(2*(1-b.eh))-g.b*a.k) ≤ g.b*(g.R*a.L-b.S)
  m1 : a.m₁*a.L ≤ g.b-1/96*(g.c)^2/(4*(1-b.eh)*g.b*a.w)

open scoped Arithmetic in
def checkRebate (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (a : Bid Wire) : Check :=
  (0 ≤ₒ a.a) &&ₒ
  (a.D*(b.eh-b.π) ≤ₒ sqr (a.a)) &&ₒ
  (0 ≤ₒ a.J) &&ₒ
  (g.c/2*((1+1/96)*a.a+(1/96*z.Z+sqr (1/96))*b.eh) ≤ₒ a.J) &&ₒ
  (a.K ≤ₒ z.Z₀*(1-z.y*b.eh)-g.U*(1+1/96*g.c)*(1+sqr (1/96))*a.J) &&ₒ
  (a.K ≤ₒ z.Z₀) &&ₒ
  (0 <ₒ a.k) &&ₒ
  (a.k ≤ₒ a.K-1/96*g.c*(1-2*z.Y)*b.S/g.d) &&ₒ
  (0 <ₒ a.w) &&ₒ
  (sqr (g.c)*(1+sqr (1/96)-b.S)/g.b+z.dc*(1-b.eh)*a.D ≤ₒ sqr (a.w)) &&ₒ
  (0 <ₒ a.m₀) &&ₒ
  (0 <ₒ a.m₁) &&ₒ
  (a.m₀*a.L ≤ₒ g.b*(g.R*a.L-b.S)) &&ₒ
  (a.m₀*a.L+1/96*(a.w/(2*(1-b.eh))-g.b*a.k) ≤ₒ g.b*(g.R*a.L-b.S)) &&ₒ
  (a.m₁*a.L ≤ₒ g.b-1/96*sqr (g.c)/(4*(1-b.eh)*g.b*a.w))

set_option maxHeartbeats 1500000 in
theorem Rebate.sound (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (a : Bid Wire) (input : (checkRebate g z b a).claim) :
    Rebate g.read z.read b.read a.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := input
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩

end Test

#print axioms Test.Price.sound
#print axioms Test.Rebate.sound
end Erdos1020.Slice.Traces.Peak
