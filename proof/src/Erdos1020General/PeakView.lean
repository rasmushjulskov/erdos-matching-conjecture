import Erdos1020General.PeakSaving

/-! Endpoint data for a closed subinterval of the excess above the star. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

structure View (α : Type) where
  l : α
  h : α
  el : α
  eh : α
  hl : α
  hu : α
  π : α
  S : α

def View.read (z : View Wire) : View ℝ :=
  ⟨z.l.value,z.h.value,z.el.value,z.eh.value,z.hl.value,z.hu.value,
   z.π.value,z.S.value⟩

structure Fits (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) : Prop where
  l0 : 0 ≤ b.l
  ord : b.l ≤ b.h
  h1 : b.h ≤ 1/10
  e0 : 0 ≤ b.el
  e1 : b.eh < 1
  e2 : b.el ≤ b.eh
  el : b.el ≤ z.e₀+b.l
  eh : z.e₁+b.h ≤ b.eh
  h0 : 0 ≤ b.hl
  hl : b.hl ≤ (1-g.B)*(1-b.eh)
  hu : (1-g.b)*(1-b.el) ≤ b.hu
  h2 : b.hu ≤ 1
  pp : 0 ≤ b.π
  pe : b.π ≤ b.eh
  pi : b.π ≤ z.Y*(1-g.B)*(1-b.hu)
  su : 1+(1/96)^2*b.eh-z.Y*(1-b.hu) ≤ b.S
  sc : b.S ≤ 1+(1/96)^2

open scoped Arithmetic in
def checkFits (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) : Check :=
  (0 ≤ₒ b.l) &&ₒ
  (b.l ≤ₒ b.h) &&ₒ
  (b.h ≤ₒ 1/10) &&ₒ
  (0 ≤ₒ b.el) &&ₒ
  (b.eh <ₒ 1) &&ₒ
  (b.el ≤ₒ b.eh) &&ₒ
  (b.el ≤ₒ z.e₀+b.l) &&ₒ
  (z.e₁+b.h ≤ₒ b.eh) &&ₒ
  (0 ≤ₒ b.hl) &&ₒ
  (b.hl ≤ₒ (1-g.B)*(1-b.eh)) &&ₒ
  ((1-g.b)*(1-b.el) ≤ₒ b.hu) &&ₒ
  (b.hu ≤ₒ 1) &&ₒ
  (0 ≤ₒ b.π) &&ₒ
  (b.π ≤ₒ b.eh) &&ₒ
  (b.π ≤ₒ z.Y*(1-g.B)*(1-b.hu)) &&ₒ
  (1+sqr (1/96)*b.eh-z.Y*(1-b.hu) ≤ₒ b.S) &&ₒ
  (b.S ≤ₒ 1+sqr (1/96))

set_option maxHeartbeats 1500000 in
theorem Fits.sound (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (a : (checkFits g z b).claim) :
    Fits g.read z.read b.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ}

structure Block (i m r : ℕ) (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ)
    (M T : Row n) (G : Family n) (H : Row n → ℝ) : Prop where
  p : SetUp i m r g z
  q : Scene m r M T G H
  f : Fits g z b
  l : b.el ≤ excess r G H
  h : excess r G H ≤ b.eh

theorem Block.make (p : SetUp i m r g z) (q : Scene m r M T G H) (f : Fits g z b)
    (e : b.l ≤ excess r G H-eMin (m+1) r) (u : excess r G H-eMin (m+1) r ≤ b.h) :
    Block i m r g z b M T G H :=
  ⟨p,q,f,by linarith only [f.el,p.epi,e],by linarith only [f.eh,p.epf,u]⟩

end Test

#print axioms Test.Fits.sound
#print axioms Test.Block.make
end Erdos1020.Slice.Traces.Peak
