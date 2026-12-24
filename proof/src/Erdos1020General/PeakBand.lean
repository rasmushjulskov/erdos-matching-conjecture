import Erdos1020General.PeakStar
import Erdos1020General.RankTilt

/-! Additional checked endpoints for the disjoint residual and adjacent weight ratios. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

structure Shelf (α : Type) where
  y : α
  Y : α
  d₃ : α
  N : α
  f : α
  ρ : α
  dc : α
  Z₀ : α
  Z : α
  e₀ : α
  e₁ : α
  v₀ : α

def Shelf.read (z : Shelf Wire) : Shelf ℝ :=
  ⟨z.y.value,z.Y.value,z.d₃.value,z.N.value,z.f.value,z.ρ.value,
   z.dc.value,z.Z₀.value,z.Z.value,z.e₀.value,z.e₁.value,z.v₀.value⟩

structure Range (g : Gauge ℝ) (z : Shelf ℝ) : Prop where
  y : z.y = 1-g.R
  y0 : z.Y = 1-g.U
  d3 : 0 < z.d₃
  d3t : z.d₃ ≤ 1-3*(1/96)*z.y
  nn : 1+1/96*g.U ≤ z.N
  ff : 1+(1/96)*g.U/g.d ≤ z.f
  rho : 1/96/g.d ≤ z.ρ
  u3 : 1/2 ≤ g.R
  a1 : g.B ≤ 3/8
  a2 : 5/8 ≤ 1-g.B
  a3 : 2/5*(1-g.b) ≤ 1-2*g.B
  dc : (g.U)^2*(1-2*z.Y)/((g.t)^2*z.d₃)*(1+z.ρ) ≤ z.dc
  dp : 0 < z.dc
  z0 : 0 < z.Z₀
  zl : z.Z₀ ≤ g.d*(1+g.b*z.Y/g.U)/(2*(1+1/96))
  zh : (1+g.B*z.y/g.R)/(2*(1-1/96)-(1/96)^2) ≤ z.Z
  zz : z.Z₀ ≤ z.Z
  zu : z.Z < 1
  e0 : 0 ≤ z.e₀
  el : z.e₀ ≤ z.Y*g.E
  eh : z.y*g.F ≤ z.e₁
  eo : z.e₀ ≤ z.e₁
  e1 : z.e₁+1/10 < 1
  vp : 0 < z.v₀
  vl : z.v₀ ≤ (211/250)*((1-z.e₁)^2/g.U)

open scoped Arithmetic in
def checkRange (g : Gauge Wire) (z : Shelf Wire) : Check :=
  (z.y =ₒ 1-g.R) &&ₒ
  (z.Y =ₒ 1-g.U) &&ₒ
  (0 <ₒ z.d₃) &&ₒ
  (z.d₃ ≤ₒ 1-3*(1/96)*z.y) &&ₒ
  (1+1/96*g.U ≤ₒ z.N) &&ₒ
  (1+(1/96)*g.U/g.d ≤ₒ z.f) &&ₒ
  (1/96/g.d ≤ₒ z.ρ) &&ₒ
  (1/2 ≤ₒ g.R) &&ₒ
  (g.B ≤ₒ 3/8) &&ₒ
  (5/8 ≤ₒ 1-g.B) &&ₒ
  (2/5*(1-g.b) ≤ₒ 1-2*g.B) &&ₒ
  (sqr (g.U)*(1-2*z.Y)/(sqr (g.t)*z.d₃)*(1+z.ρ) ≤ₒ z.dc) &&ₒ
  (0 <ₒ z.dc) &&ₒ
  (0 <ₒ z.Z₀) &&ₒ
  (z.Z₀ ≤ₒ g.d*(1+g.b*z.Y/g.U)/(2*(1+1/96))) &&ₒ
  ((1+g.B*z.y/g.R)/(2*(1-1/96)-sqr (1/96)) ≤ₒ z.Z) &&ₒ
  (z.Z₀ ≤ₒ z.Z) &&ₒ
  (z.Z <ₒ 1) &&ₒ
  (0 ≤ₒ z.e₀) &&ₒ
  (z.e₀ ≤ₒ z.Y*g.E) &&ₒ
  (z.y*g.F ≤ₒ z.e₁) &&ₒ
  (z.e₀ ≤ₒ z.e₁) &&ₒ
  (z.e₁+1/10 <ₒ 1) &&ₒ
  (0 <ₒ z.v₀) &&ₒ
  (z.v₀ ≤ₒ (211/250)*(sqr (1-z.e₁)/g.U))

set_option maxHeartbeats 1500000 in
theorem Range.sound (g : Gauge Wire) (z : Shelf Wire) (a : (checkRange g z).claim) :
    Range g.read z.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩

structure SetUp (i m r : ℕ) (g : Gauge ℝ) (z : Shelf ℝ) : Prop where
  band : InBand i m r g
  cut : Range g z

open scoped Arithmetic in
def shelfTest (i j : ℕ) (g : Gauge Wire) (z : Shelf Wire) : Check :=
  axisTest i j g &&ₒ checkRange g z

theorem set_up {i j : ℕ} {g : Gauge Wire} {z : Shelf Wire} (hi : 3 ≤ i) (hm : 96 ≤ m)
    (t : Cuts i j r) (h : (shelfTest i j g z).code = true) : SetUp i m r g.read z.read := by
  change ((axisTest i j g).code && (checkRange g z).code) = true at h
  obtain ⟨e,s⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨in_band hi hm t e,Range.sound _ _ ((checkRange g z).sound s)⟩

end Test

#print axioms Test.Range.sound
#print axioms Test.set_up
end Erdos1020.Slice.Traces.Peak
