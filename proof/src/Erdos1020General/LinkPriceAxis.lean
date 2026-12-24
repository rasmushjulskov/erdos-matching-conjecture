import Erdos1020General.LinkPriceRankEnds

/-! Common rank endpoints and guards. Lowercase y bounds 1/r above
and capital Y bounds it below. The numerical program uses positive
denominators throughout. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}

structure Axis (α : Type) where
  X : α
  y : α
  Y : α
  E : α
  Ep : α
  b₀ : α
  b : α
  B : α
  I : α
  el : α

def Axis.read (z : Axis Wire) : Axis ℝ :=
  ⟨z.X.value,z.y.value,z.Y.value,z.E.value,z.Ep.value,z.b₀.value,
    z.b.value,z.B.value,z.I.value,z.el.value⟩

namespace Axis
variable {α : Type} [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 10] [Add α] [Sub α] [Mul α] [Div α] (z : Axis α)

def R := 1-z.y
def U := 1-z.Y
def d := 1-z.X*z.y
def d₂ := 1-2*z.X*z.y
def d₃ := 1-3*z.X*z.y
def F := 1+z.X*z.U
def c := z.X*z.U/z.d₂
def ρ := z.X/z.d
def a₀ := 1-z.b
def ap := 1-z.b₀
def A₀ := 1-z.B
def al₀ := 1/z.b-1
def al := 1/z.b₀-1
def slope := (1/z.b₀+z.y/z.R)/2
def th₀ := 1-z.B*z.U
def th := (1-z.b₀*z.R)/(1-z.X*z.U)
def xi := z.X*z.th
def s := 1+z.X*z.R-z.X/z.b₀
def Z₀ := z.d*(1+z.b₀*z.Y/z.U)/(2*(1+z.X))
def Z := (1+z.B*z.y/z.R)/(2*(1-z.X)-z.X*z.X)
def ef := 3/10+z.y*z.Ep
def u := 1-z.el
def x2 := z.X*z.X
def x4 := z.x2*z.x2
def pi (e : α) := z.Y*z.a₀*(1-z.ap*(1-e))
def q (e : α) := 1+z.al₀*(1-z.X)*e

end Axis

structure Edges (z : Axis ℝ) : Prop where
  Xp : 0 < z.X
  X1 : z.X ≤ 1/49
  Y0 : 0 ≤ z.Y
  ys : z.Y ≤ z.y
  y1 : z.y ≤ 1/3
  ep : 0 < z.E
  eu : z.E ≤ z.Ep
  e1 : z.Ep < 1
  bp : 0 < z.b₀
  bl : z.b₀ ≤ z.b
  bh : z.b ≤ z.B
  Bu : z.B < 3/8
  e0 : 0 < z.el
  lo : z.el ≤ 1/10+z.Y*z.E
  mid : z.el < 27/100
  end0 : 27/100 < z.ef
  end1 : z.ef < 1
  il : z.al₀ ≤ z.I
  ih : z.I ≤ z.al
  a1 : 1 ≤ z.al₀
  a2 : z.U*z.ap < z.al₀
  th0 : 0 < z.th₀
  th1 : z.th₀ ≤ z.th
  xi : 2*z.xi < 1
  b2 : 2*z.xi < z.b₀
  sp : 0 < z.s
  zp : 0 < z.Z₀
  zs : z.Z₀ ≤ z.Z
  zu : z.Z < 1
  d0 : 0 < z.d
  d2 : 0 < z.d₂
  d3 : 0 < z.d₃
  c1 : z.c < 1
  xp : 0 < 1-z.X*z.U
  w0 : 0 < 2*(1-z.X)-z.X*z.X

open scoped Arithmetic in
def checkEdges (z : Axis Wire) : Check :=
  (0 <ₒ z.X) &&ₒ
  (z.X ≤ₒ 1/49) &&ₒ
  (0 ≤ₒ z.Y) &&ₒ
  (z.Y ≤ₒ z.y) &&ₒ
  (z.y ≤ₒ 1/3) &&ₒ
  (0 <ₒ z.E) &&ₒ
  (z.E ≤ₒ z.Ep) &&ₒ
  (z.Ep <ₒ 1) &&ₒ
  (0 <ₒ z.b₀) &&ₒ
  (z.b₀ ≤ₒ z.b) &&ₒ
  (z.b ≤ₒ z.B) &&ₒ
  (z.B <ₒ 3/8) &&ₒ
  (0 <ₒ z.el) &&ₒ
  (z.el ≤ₒ 1/10+z.Y*z.E) &&ₒ
  (z.el <ₒ 27/100) &&ₒ
  (27/100 <ₒ z.ef) &&ₒ
  (z.ef <ₒ 1) &&ₒ
  (z.al₀ ≤ₒ z.I) &&ₒ
  (z.I ≤ₒ z.al) &&ₒ
  (1 ≤ₒ z.al₀) &&ₒ
  (z.U*z.ap <ₒ z.al₀) &&ₒ
  (0 <ₒ z.th₀) &&ₒ
  (z.th₀ ≤ₒ z.th) &&ₒ
  (2*z.xi <ₒ 1) &&ₒ
  (2*z.xi <ₒ z.b₀) &&ₒ
  (0 <ₒ z.s) &&ₒ
  (0 <ₒ z.Z₀) &&ₒ
  (z.Z₀ ≤ₒ z.Z) &&ₒ
  (z.Z <ₒ 1) &&ₒ
  (0 <ₒ z.d) &&ₒ
  (0 <ₒ z.d₂) &&ₒ
  (0 <ₒ z.d₃) &&ₒ
  (z.c <ₒ 1) &&ₒ
  (0 <ₒ 1-z.X*z.U) &&ₒ
  (0 <ₒ 2*(1-z.X)-z.X*z.X)

set_option maxHeartbeats 1500000 in
theorem Edges.sound (z : Axis Wire)
    (a : (checkEdges z).claim) : Edges z.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34⟩

#print axioms Edges.sound
end Erdos1020.Slice.LinkPrice
