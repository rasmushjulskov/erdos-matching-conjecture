import Erdos1020General.LinkPriceCut

/-! All allowances for the section through the last label. In the
square-root test, kc and rc bound the two factors in a common square.
The actual density lies between h = a₋(1-.27) and a₊u₊. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ}
variable {c : LineData ℝ} {P : ℝ}
variable {u : Tariff ℝ}

structure Burden (α : Type) where
  dc : α
  Dh : α
  Th : α
  Ds : α
  S : α
  J : α
  kc : α
  kd : α
  ke : α
  kv : α
  Eo : α
  Ei : α
  rc : α

def Burden.read (z : Burden Wire) : Burden ℝ :=
  ⟨z.dc.value,z.Dh.value,z.Th.value,z.Ds.value,z.S.value,z.J.value,
    z.kc.value,z.kd.value,z.ke.value,z.kv.value,z.Eo.value,z.Ei.value,
    z.rc.value⟩

section
variable {α : Type} [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 10] [Add α] [Sub α] [Mul α] [Div α] [OfNat α 4] [OfNat α 27] [OfNat α 100]

def Axis.bound (z : Axis α) (P : α) := z.qBound (27/100) P
def Axis.chi (z : Axis α) (P : α) :=
  z.al+(z.al-1)*(z.x2+z.bound P)+z.ρ*z.bound 0*z.bound P-
    (1-z.B*z.U)*z.b₀*z.R*z.h*(1-P)/(z.b*z.b)
def Burden.extra (d : Burden α) (P : α) := blend d.Eo d.Ei P
end

structure GoodBurden (z : Axis ℝ) (c : LineData ℝ) (u : Tariff ℝ) (d : Burden ℝ) : Prop where
  dc : 0 < d.dc
  coef : z.U^2*(1-2*z.Y)*(1+z.ρ)/(z.d₂^2*z.d₃) ≤ d.dc
  dh : 0 < d.Dh
  higher : d.dc*(z.al+z.x4-z.pi z.el-u.V/z.u) ≤ d.Dh*z.a₀
  th : 0 < d.Th
  off : (1+z.ρ)*(z.al+z.x4)/z.a₀+z.x2*d.Dh ≤ d.Th
  ds : 0 < d.Ds
  var : ((z.al+z.ρ*z.bound 0)^2)^2 ≤ 28/5*d.Ds^2
  s : 0 ≤ d.S
  root : (1-2*z.Y)/z.d₂*d.Ds^2 ≤ d.S^2
  j : 0 ≤ d.J
  cdf : (1-2*z.Y)*z.U ≤ (4*z.b₀*d.J)^2
  kc : 0 < d.kc
  rc : 0 ≤ d.rc
  kc2 : z.L₂*d.Dh ≤ d.kc^2
  cross : z.L₂ ≤ d.kc*d.rc
  kd : 0 < d.kd
  kd2 : (z.K*d.S)^2 ≤ d.kd^2*z.h
  ke : 0 ≤ d.ke
  extra : z.X*(d.Dh*z.lip+z.K*d.Th/z.d) ≤ d.ke
  kv : 0 < d.kv
  cap : d.kv*z.K*(1+z.ρ)*z.ap*z.u+z.X ≤ (1-z.xi)*z.b₀
  absorb : d.dc*(14/25*d.rc/2+z.X*d.kv*(z.lip+z.K*z.x2/z.d)) < 1
  drift : z.al*(14/25)^2 < c.d+c.m
  eo : 0 ≤ d.Eo
  ei : 0 ≤ d.Ei
  left : z.K*(z.chi 0-u.V) ≤ z.d*d.Eo
  right : z.K*(z.chi 1-u.V) ≤ z.d*d.Ei

open scoped Arithmetic in
def checkBurden (z : Axis Wire) (c : LineData Wire) (u : Tariff Wire) (d : Burden Wire) : Check :=
  (0 <ₒ d.dc) &&ₒ
  (sqr z.U*(1-2*z.Y)*(1+z.ρ)/(sqr z.d₂*z.d₃) ≤ₒ d.dc) &&ₒ
  (0 <ₒ d.Dh) &&ₒ
  (d.dc*(z.al+z.x4-z.pi z.el-u.V/z.u) ≤ₒ d.Dh*z.a₀) &&ₒ
  (0 <ₒ d.Th) &&ₒ
  ((1+z.ρ)*(z.al+z.x4)/z.a₀+z.x2*d.Dh ≤ₒ d.Th) &&ₒ
  (0 <ₒ d.Ds) &&ₒ
  (sqr (sqr (z.al+z.ρ*z.bound 0)) ≤ₒ 28/5*sqr d.Ds) &&ₒ
  (0 ≤ₒ d.S) &&ₒ
  ((1-2*z.Y)/z.d₂*sqr d.Ds ≤ₒ sqr d.S) &&ₒ
  (0 ≤ₒ d.J) &&ₒ
  ((1-2*z.Y)*z.U ≤ₒ sqr (4*z.b₀*d.J)) &&ₒ
  (0 <ₒ d.kc) &&ₒ
  (0 ≤ₒ d.rc) &&ₒ
  (z.L₂*d.Dh ≤ₒ sqr d.kc) &&ₒ
  (z.L₂ ≤ₒ d.kc*d.rc) &&ₒ
  (0 <ₒ d.kd) &&ₒ
  (sqr (z.K*d.S) ≤ₒ sqr d.kd*z.h) &&ₒ
  (0 ≤ₒ d.ke) &&ₒ
  (z.X*(d.Dh*z.lip+z.K*d.Th/z.d) ≤ₒ d.ke) &&ₒ
  (0 <ₒ d.kv) &&ₒ
  (d.kv*z.K*(1+z.ρ)*z.ap*z.u+z.X ≤ₒ (1-z.xi)*z.b₀) &&ₒ
  (d.dc*(14/25*d.rc/2+z.X*d.kv*(z.lip+z.K*z.x2/z.d)) <ₒ 1) &&ₒ
  (z.al*sqr (14/25) <ₒ c.d+c.m) &&ₒ
  (0 ≤ₒ d.Eo) &&ₒ
  (0 ≤ₒ d.Ei) &&ₒ
  (z.K*(z.chi 0-u.V) ≤ₒ z.d*d.Eo) &&ₒ
  (z.K*(z.chi 1-u.V) ≤ₒ z.d*d.Ei)

set_option maxHeartbeats 1500000 in
theorem GoodBurden.sound (z : Axis Wire) (c : LineData Wire) (u : Tariff Wire) (d : Burden Wire)
    (a : (checkBurden z c u d).claim) : GoodBurden z.read c.read u.read d.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27⟩

#print axioms GoodBurden.sound
end Erdos1020.Slice.LinkPrice
