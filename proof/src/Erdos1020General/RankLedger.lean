import Erdos1020General.RankReserves

/-! Account for the two negative terms separately before testing the affine margin at both endpoints. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Ordered.Sections
variable {i j : ℕ} {g : Gauge ℝ}

structure Ledger (α : Type) where
  price : α
  grad : α
  base : α
  err : α
  through : α
  sq : α
  cov : α
  lip : α
  zeta : α
  charge : α
  extra : α

def Ledger.read (z : Ledger Wire) : Ledger ℝ :=
  ⟨z.price.value,z.grad.value,z.base.value,z.err.value,z.through.value,z.sq.value,
   z.cov.value,z.lip.value,z.zeta.value,z.charge.value,z.extra.value⟩

structure Charges (g : Gauge ℝ) (b : Panel ℝ) (z : Design ℝ) (t : Ledger ℝ) : Prop where
  phi : (z.s.p+z.s.z*z.s.q)/g.l ≤ t.price
  grad : z.s.q/g.l ≤ t.grad
  zp : 0 ≤ t.zeta
  zeta : t.zeta ≤ g.d*(1-b.eh)/(2*(1+1/96))
  bn : 0 ≤ t.base
  base : t.base ≤ 0 ∨ t.base ≤ (z.s.p+z.s.z*z.s.q)/g.U*b.hl-t.grad/g.l*(g.B*(b.M+(1/96)^2*b.D))
  sq : g.c*(1/(16*g.b)+1/96/(1-1/96)*g.B*b.D) ≤ t.sq
  err : (z.d.p+z.d.bump)*b.hu*g.a*z.w.u ≤ t.err
  through : g.U*b.hu*(z.d.K+(z.d.p+z.d.bump)*b.M) ≤ t.through
  cov : z.s.q/(1-1/96)*(z.w.a/2+1/96/g.d*z.w.b) ≤ t.cov
  lip : 1/96*t.grad*(g.U*b.D/2+(1-g.l)*(b.D+1)/(4*g.l)) ≤ t.lip

open scoped Arithmetic in
def checkCharges (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) (t : Ledger Wire) : Check :=
  ((z.s.p+z.s.z*z.s.q)/g.l ≤ₒ t.price) &&ₒ
  (z.s.q/g.l ≤ₒ t.grad) &&ₒ
  (0 ≤ₒ t.zeta) &&ₒ
  (t.zeta ≤ₒ g.d*(1-b.eh)/(2*(1+1/96))) &&ₒ
  (0 ≤ₒ t.base) &&ₒ
  (t.base ≤ₒ 0 ||ₒ t.base ≤ₒ (z.s.p+z.s.z*z.s.q)/g.U*b.hl-t.grad/g.l*(g.B*(b.M+sqr (1/96)*b.D))) &&ₒ
  (g.c*(1/(16*g.b)+1/96/(1-1/96)*g.B*b.D) ≤ₒ t.sq) &&ₒ
  ((z.d.p+z.d.bump)*b.hu*g.a*z.w.u ≤ₒ t.err) &&ₒ
  (g.U*b.hu*(z.d.K+(z.d.p+z.d.bump)*b.M) ≤ₒ t.through) &&ₒ
  (z.s.q/(1-1/96)*(z.w.a/2+1/96/g.d*z.w.b) ≤ₒ t.cov) &&ₒ
  (1/96*t.grad*(g.U*b.D/2+(1-g.l)*(b.D+1)/(4*g.l)) ≤ₒ t.lip)

set_option maxHeartbeats 1500000 in
theorem Charges.sound (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) (t : Ledger Wire) (a : (checkCharges g b z t).claim) :
    Charges g.read b.read z.read t.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

structure Bill (g : Gauge ℝ) (b : Panel ℝ) (z : Design ℝ) (t : Ledger ℝ) : Prop where
  cn : 0 ≤ t.charge
  charge : t.sq+t.err+z.w.j+t.through-t.zeta*((1-g.B)*b.el) ≤ t.charge
  en : 0 ≤ t.extra
  extra : t.cov+t.lip-t.zeta*t.base ≤ t.extra
  low : t.price*(g.B*b.V+1/96*t.charge)+1/96*t.extra < b.hl*(z.rt.k+(1-z.rt.k)*(b.V/b.M))
  high : t.price*(g.B*b.M+1/96*t.charge)+1/96*t.extra < b.hl

open scoped Arithmetic in
def checkBill (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) (t : Ledger Wire) : Check :=
  (0 ≤ₒ t.charge) &&ₒ
  (t.sq+t.err+z.w.j+t.through-t.zeta*((1-g.B)*b.el) ≤ₒ t.charge) &&ₒ
  (0 ≤ₒ t.extra) &&ₒ
  (t.cov+t.lip-t.zeta*t.base ≤ₒ t.extra) &&ₒ
  (t.price*(g.B*b.V+1/96*t.charge)+1/96*t.extra <ₒ b.hl*(z.rt.k+(1-z.rt.k)*(b.V/b.M))) &&ₒ
  (t.price*(g.B*b.M+1/96*t.charge)+1/96*t.extra <ₒ b.hl)

set_option maxHeartbeats 1500000 in
theorem Bill.sound (g : Gauge Wire) (b : Panel Wire) (z : Design Wire) (t : Ledger Wire) (a : (checkBill g b z t).claim) :
    Bill g.read b.read z.read t.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5⟩

end Test

#print axioms Test.Charges.sound
#print axioms Test.Bill.sound
end Erdos1020.Slice.Traces.Low
