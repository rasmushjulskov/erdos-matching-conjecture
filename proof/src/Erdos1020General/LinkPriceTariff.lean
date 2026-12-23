import Erdos1020General.LinkPriceCase
import Erdos1020General.LinkPriceOffer

/-! Parameters for the shifted price. The two affine branches of the
variance test are checked independently at both endpoints. -/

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

structure Tariff (α : Type) where
  V : α
  M : α
  C : α
  H : α
  qo : α
  qi : α
  zo : α
  zi : α

def Tariff.read (z : Tariff Wire) : Tariff ℝ :=
  ⟨z.V.value,z.M.value,z.C.value,z.H.value,z.qo.value,z.qi.value,
    z.zo.value,z.zi.value⟩

section
variable {α : Type} [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 10] [Add α] [Sub α] [Mul α] [Div α] [OfNat α 4] [OfNat α 27] [OfNat α 100]

def blend (u v t : α) := u*(1-t)+v*t

namespace Axis
variable (z : Axis α)
def l := (1-2*z.y)*z.d/z.R
def L := (1-2*z.Y)/z.U
def L₂ := (1-3*z.Y)/z.U
def K := z.U/(1-z.X)
def primary (e : α) := z.q e-z.x2*(z.al+z.x4)
def secondary (b : Fees α) (e : α) := z.primary e-z.X*(z.drift e-b.G/z.b)
def shift (e P : α) := z.al*e+(1-e)*(z.U*z.ap*(1-P)+z.X*z.Z*P)
def qBound (e P : α) := z.al*e+(1-e)*(z.U*z.ap*(1-P))
def h := z.a₀*(1-27/100)
end Axis

namespace Tariff
variable (u : Tariff α)
def q (P : α) := blend u.qo u.qi P
def floor (P : α) := blend u.zo u.zi P
def knot (z : Axis α) (P : α) := (u.q P+u.floor P)/z.L
end Tariff
end

structure GoodTariff (z : Axis ℝ) (b : Fees ℝ) (u : Tariff ℝ) : Prop where
  y : z.y ≤ 1/4
  l : 0 < z.l
  lL : z.l ≤ z.L
  L : z.L ≤ 1
  sec : 0 ≤ z.L₂
  vp : 0 < u.V
  vl : u.V ≤ (1-z.el)*z.primary z.el
  vr : u.V ≤ (1-27/100)*z.primary (27/100)
  wl : u.V ≤ (1-z.el)*z.secondary b z.el
  wr : u.V ≤ (1-27/100)*z.secondary b (27/100)
  mon : z.X*z.Z*(1+2*z.x2) ≤ z.al₀*(1-z.X)
  mp : 0 < u.M
  ml : u.M ≤ z.R*u.V
  cp : 0 < u.C
  ch : (1+z.x2)*(1-z.Y*z.E) ≤ (1-z.X)*u.C
  hp : 0 < u.H
  hh : z.L ≤ (1-z.X)*u.H
  joint : u.M*(u.H-1) ≤ z.L*u.C^2
  tight : u.M*u.H*(u.H-1) < z.L*u.C^2
  budget : z.Z ≤ z.R*z.a₀*(z.al₀+z.Y-z.X*z.Z*z.F)
  qo : z.shift z.el 0 ≤ u.qo
  qi : z.shift z.el 1 ≤ u.qi
  zo : u.zo ≤ z.floor z.el 0
  zi : u.zi ≤ z.floor z.el 1
  qp : 0 < u.qi
  qq : u.qi ≤ u.qo
  zp : 0 < u.zo
  zz : u.zo ≤ u.zi
  go : 0 < u.C+(u.H-1)*u.knot z 0
  gi : 0 < u.C+(u.H-1)*u.knot z 1

open scoped Arithmetic in
def checkTariff (z : Axis Wire) (b : Fees Wire) (u : Tariff Wire) : Check :=
  (z.y ≤ₒ 1/4) &&ₒ
  (0 <ₒ z.l) &&ₒ
  (z.l ≤ₒ z.L) &&ₒ
  (z.L ≤ₒ 1) &&ₒ
  (0 ≤ₒ z.L₂) &&ₒ
  (0 <ₒ u.V) &&ₒ
  (u.V ≤ₒ (1-z.el)*z.primary z.el) &&ₒ
  (u.V ≤ₒ (1-27/100)*z.primary (27/100)) &&ₒ
  (u.V ≤ₒ (1-z.el)*z.secondary b z.el) &&ₒ
  (u.V ≤ₒ (1-27/100)*z.secondary b (27/100)) &&ₒ
  (z.X*z.Z*(1+2*z.x2) ≤ₒ z.al₀*(1-z.X)) &&ₒ
  (0 <ₒ u.M) &&ₒ
  (u.M ≤ₒ z.R*u.V) &&ₒ
  (0 <ₒ u.C) &&ₒ
  ((1+z.x2)*(1-z.Y*z.E) ≤ₒ (1-z.X)*u.C) &&ₒ
  (0 <ₒ u.H) &&ₒ
  (z.L ≤ₒ (1-z.X)*u.H) &&ₒ
  (u.M*(u.H-1) ≤ₒ z.L*sqr u.C) &&ₒ
  (u.M*u.H*(u.H-1) <ₒ z.L*sqr u.C) &&ₒ
  (z.Z ≤ₒ z.R*z.a₀*(z.al₀+z.Y-z.X*z.Z*z.F)) &&ₒ
  (z.shift z.el 0 ≤ₒ u.qo) &&ₒ
  (z.shift z.el 1 ≤ₒ u.qi) &&ₒ
  (u.zo ≤ₒ z.floor z.el 0) &&ₒ
  (u.zi ≤ₒ z.floor z.el 1) &&ₒ
  (0 <ₒ u.qi) &&ₒ
  (u.qi ≤ₒ u.qo) &&ₒ
  (0 <ₒ u.zo) &&ₒ
  (u.zo ≤ₒ u.zi) &&ₒ
  (0 <ₒ u.C+(u.H-1)*u.knot z 0) &&ₒ
  (0 <ₒ u.C+(u.H-1)*u.knot z 1)

set_option maxHeartbeats 1500000 in
theorem GoodTariff.sound (z : Axis Wire) (b : Fees Wire) (u : Tariff Wire)
    (a : (checkTariff z b u).claim) : GoodTariff z.read b.read u.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩

#print axioms GoodTariff.sound
end Erdos1020.Slice.LinkPrice
