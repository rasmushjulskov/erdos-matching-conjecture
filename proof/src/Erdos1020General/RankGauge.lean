import Erdos1020General.RankDebt
import Erdos1020General.OuterConstants

/-! Tests shared by every cost comparison in the same range of ranks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

structure Gauge (α : Type) where
  R : α
  U : α
  E : α
  F : α
  b : α
  B : α
  d : α
  t : α
  l : α
  c : α
  sig : α
  a : α
  cap : α
  f : α
  z : α

def Gauge.read (z : Gauge Wire) : Gauge ℝ :=
  ⟨z.R.value,z.U.value,z.E.value,z.F.value,z.b.value,z.B.value,
   z.d.value,z.t.value,z.l.value,z.c.value,z.sig.value,z.a.value,
   z.cap.value,z.f.value,z.z.value⟩

structure Basis (i : ℕ) (g : Gauge ℝ) : Prop where
  rp : 0 < g.R
  ru : g.R ≤ g.U
  u1 : g.U ≤ 1
  ra : g.R ≤ 1-1/(i:ℝ)
  ep : 0 < g.E
  ef : g.E ≤ g.F
  f1 : g.F < 1
  fe : (finite i).value ≤ g.F
  bp : 1/96 ≤ g.b
  bt : g.b ≤ g.R*g.E/(1-(1-g.R)*g.E)
  btp : g.U*g.F/(1-(1-g.U)*g.F) ≤ g.B
  be : g.b ≤ g.B
  b1 : 2*g.B ≤ 1

open scoped Arithmetic in
def checkBasis (i : ℕ) (g : Gauge Wire) : Check :=
  (0 <ₒ g.R) &&ₒ
  (g.R ≤ₒ g.U) &&ₒ
  (g.U ≤ₒ 1) &&ₒ
  (g.R ≤ₒ 1-1/(Outer.Test.number i)) &&ₒ
  (0 <ₒ g.E) &&ₒ
  (g.E ≤ₒ g.F) &&ₒ
  (g.F <ₒ 1) &&ₒ
  ((finite i) ≤ₒ g.F) &&ₒ
  (1/96 ≤ₒ g.b) &&ₒ
  (g.b ≤ₒ g.R*g.E/(1-(1-g.R)*g.E)) &&ₒ
  (g.U*g.F/(1-(1-g.U)*g.F) ≤ₒ g.B) &&ₒ
  (g.b ≤ₒ g.B) &&ₒ
  (2*g.B ≤ₒ 1)

set_option maxHeartbeats 1500000 in
theorem Basis.sound (i : ℕ) (g : Gauge Wire) (a : (checkBasis i g).claim) :
    Basis i g.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩

structure Scales (g : Gauge ℝ) : Prop where
  dp : 0 < g.d
  dl : g.d ≤ 1-1/96*(1-g.R)
  tp : 0 < g.t
  tl : g.t ≤ 1-2*(1/96)*(1-g.R)
  lp : 0 < g.l
  ll : g.l ≤ g.R*g.d
  cp : 0 < g.c
  ct : g.U/g.t ≤ g.c
  sp : 0 < g.sig
  st : g.U/(g.d*g.t) ≤ (g.sig)^2
  ap : 0 < g.a
  al : 1/g.b-1 ≤ g.a
  kp : 0 < g.cap
  kt : (1+1/96/g.d)/g.b ≤ g.cap
  fp : 0 ≤ g.f
  fd : g.f ≤ g.d
  fx : g.f ≤ 1-(1/96)^2
  zt : g.z ≤ (1-g.U)*(1+1/96*g.R)*(g.b*(1+1/96*g.R)-1/96)

open scoped Arithmetic in
def checkScales (g : Gauge Wire) : Check :=
  (0 <ₒ g.d) &&ₒ
  (g.d ≤ₒ 1-1/96*(1-g.R)) &&ₒ
  (0 <ₒ g.t) &&ₒ
  (g.t ≤ₒ 1-2*(1/96)*(1-g.R)) &&ₒ
  (0 <ₒ g.l) &&ₒ
  (g.l ≤ₒ g.R*g.d) &&ₒ
  (0 <ₒ g.c) &&ₒ
  (g.U/g.t ≤ₒ g.c) &&ₒ
  (0 <ₒ g.sig) &&ₒ
  (g.U/(g.d*g.t) ≤ₒ sqr (g.sig)) &&ₒ
  (0 <ₒ g.a) &&ₒ
  (1/g.b-1 ≤ₒ g.a) &&ₒ
  (0 <ₒ g.cap) &&ₒ
  ((1+1/96/g.d)/g.b ≤ₒ g.cap) &&ₒ
  (0 ≤ₒ g.f) &&ₒ
  (g.f ≤ₒ g.d) &&ₒ
  (g.f ≤ₒ 1-sqr (1/96)) &&ₒ
  (g.z ≤ₒ (1-g.U)*(1+1/96*g.R)*(g.b*(1+1/96*g.R)-1/96))

set_option maxHeartbeats 1500000 in
theorem Scales.sound (g : Gauge Wire) (a : (checkScales g).claim) :
    Scales g.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩

end Test

#print axioms Test.Basis.sound
#print axioms Test.Scales.sound
end Erdos1020.Slice.Traces.Low
