import Erdos1020General.LinkPriceParameters
import Erdos1020General.LinkPriceInterpolation
import Erdos1020General.LinkPriceUpper
import Erdos1020General.LinkPriceSigned

/-! Sufficient rational endpoint data for the three fees in (3).
The two tests for S deliberately use different denominators. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}

structure Fees (α : Type) where
  T : α
  d : α
  H : α
  K : α
  N : α
  D : α
  S : α
  A : α
  p : α
  w : α
  G : α

def Fees.read (z : Fees Wire) : Fees ℝ :=
  ⟨z.T.value,z.d.value,z.H.value,z.K.value,z.N.value,z.D.value,
    z.S.value,z.A.value,z.p.value,z.w.value,z.G.value⟩

section
variable {α : Type} [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 10] [Add α] [Sub α] [Mul α] [Div α]

namespace Axis
variable (z : Axis α)

def drift (e : α) := z.Z*(1+(1+2*z.x2)*e)
def ceil (e : α) := z.al+z.x4-z.pi e-z.q e+z.X*z.drift e
def w0 := z.el-z.pi z.el
def w1 := 1-z.Y*z.a₀*z.ap
def adjust (e : α) := (z.X*z.Z+z.x2)*e-z.pi e
def jac := 1+(2*z.A₀-1)/(z.ap*z.u+(2*z.ap-1)*z.el)

end Axis

def Fees.roof (b : Fees α) (z : Axis α) (e : α) := b.T-b.d*(e-z.el)

end

structure CheckedFees (z : Axis ℝ) (b : Fees ℝ) : Prop where
  T0 : 0 < b.T
  d0 : 0 < b.d
  w0 : 0 < z.w0
  w1 : 0 < z.w1
  lo : z.ceil z.el ≤ (1-z.x2)*b.roof z z.el
  hi : z.ceil z.ef ≤ (1-z.x2)*b.roof z z.ef
  H0 : 0 ≤ b.H
  k : z.w1*b.T-b.d*z.w0 ≤ b.K
  square : 4*z.w1*b.d*z.w0*b.T+b.K^2 ≤ 4*z.w1*b.d*b.H^2
  lc : z.adjust z.el ≤ b.N
  hc : z.adjust z.ef ≤ b.N
  D0 : 0 ≤ b.D
  D1 : z.U-4*z.Y ≤ b.D
  ns : z.R*(1-z.X)/(2+z.X*b.D)*b.N ≤ b.S
  ps : z.U/(2*z.d₂)*b.N ≤ b.S
  a0 : 0 ≤ b.A
  a1 : z.B*(z.U*(1+z.X)/(2*z.d₂)*b.H+b.S) ≤ b.A
  jac : 0 < z.jac
  p0 : 0 ≤ b.p
  left : z.b*(z.al^2)^2 ≤ 16*z.th₀*z.jac*(z.q z.el)^2*(1-z.el)*b.p
  right : z.b*(z.al^2)^2 ≤ 16*z.th₀*z.jac*(z.q z.ef)^2*(1-z.ef)*b.p
  w : 0 ≤ b.w
  dist : z.X*(b.T+z.u*z.Z^2) ≤ 4*z.q z.el*b.w
  total : b.A+b.p+b.w ≤ b.G

open scoped Arithmetic in
def checkCheckedFees (z : Axis Wire) (b : Fees Wire) : Check :=
  (0 <ₒ b.T) &&ₒ
  (0 <ₒ b.d) &&ₒ
  (0 <ₒ z.w0) &&ₒ
  (0 <ₒ z.w1) &&ₒ
  (z.ceil z.el ≤ₒ (1-z.x2)*b.roof z z.el) &&ₒ
  (z.ceil z.ef ≤ₒ (1-z.x2)*b.roof z z.ef) &&ₒ
  (0 ≤ₒ b.H) &&ₒ
  (z.w1*b.T-b.d*z.w0 ≤ₒ b.K) &&ₒ
  (4*z.w1*b.d*z.w0*b.T+sqr b.K ≤ₒ 4*z.w1*b.d*sqr b.H) &&ₒ
  (z.adjust z.el ≤ₒ b.N) &&ₒ
  (z.adjust z.ef ≤ₒ b.N) &&ₒ
  (0 ≤ₒ b.D) &&ₒ
  (z.U-4*z.Y ≤ₒ b.D) &&ₒ
  (z.R*(1-z.X)/(2+z.X*b.D)*b.N ≤ₒ b.S) &&ₒ
  (z.U/(2*z.d₂)*b.N ≤ₒ b.S) &&ₒ
  (0 ≤ₒ b.A) &&ₒ
  (z.B*(z.U*(1+z.X)/(2*z.d₂)*b.H+b.S) ≤ₒ b.A) &&ₒ
  (0 <ₒ z.jac) &&ₒ
  (0 ≤ₒ b.p) &&ₒ
  (z.b*sqr (sqr z.al) ≤ₒ 16*z.th₀*z.jac*sqr (z.q z.el)*(1-z.el)*b.p) &&ₒ
  (z.b*sqr (sqr z.al) ≤ₒ 16*z.th₀*z.jac*sqr (z.q z.ef)*(1-z.ef)*b.p) &&ₒ
  (0 ≤ₒ b.w) &&ₒ
  (z.X*(b.T+z.u*sqr z.Z) ≤ₒ 4*z.q z.el*b.w) &&ₒ
  (b.A+b.p+b.w ≤ₒ b.G)

set_option maxHeartbeats 1500000 in
theorem CheckedFees.sound (z : Axis Wire) (b : Fees Wire)
    (a : (checkCheckedFees z b).claim) : CheckedFees z.read b.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23⟩


namespace CheckedFees
variable {b : Fees ℝ} (v : CheckedFees z b)
include v

theorem gamma : 0 ≤ b.G := (add_nonneg (add_nonneg v.a0 v.p0) v.w).trans v.total

theorem ceiling (l : z.el ≤ e) (h : e ≤ z.ef) :
    z.ceil e ≤ (1-z.x2)*b.roof z e := by
  apply affine_le (a := z.ceil) (b := fun s => (1-z.x2)*b.roof z s) _ _ l h v.lo v.hi
  · intro x y t
    dsimp only [Axis.ceil,Axis.drift,Axis.pi,Axis.q]
    ring
  intro x y t
  dsimp only [Fees.roof]
  ring

theorem correction (l : z.el ≤ e) (h : e ≤ z.ef) : z.adjust e ≤ b.N := by
  apply affine_le (a := z.adjust) _ (Flat.const _) l h v.lc v.hc
  intro x y t
  dsimp only [Axis.adjust,Axis.pi]
  ring

theorem parabola_bound (l : z.el ≤ e) :
    (e-z.pi e)*b.roof z e ≤ b.H^2 := by
  have q : e-z.pi e = z.w0+z.w1*(e-z.el) := by
    dsimp only [Axis.pi,Axis.w0,Axis.w1]
    ring
  rw [q]
  exact vertex v.d0 v.w1 (sub_nonneg.mpr l) v.k v.square

end CheckedFees

#print axioms CheckedFees.sound
#print axioms CheckedFees.ceiling
#print axioms CheckedFees.correction
#print axioms CheckedFees.parabola_bound
end Erdos1020.Slice.LinkPrice
