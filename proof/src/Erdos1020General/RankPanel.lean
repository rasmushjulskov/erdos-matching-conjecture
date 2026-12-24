import Erdos1020General.RankTilt

/-! Each interval in the excess above the star is split by the energy. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Ordered.Sections
variable {i j : ℕ} {g : Gauge ℝ}

structure Panel (α : Type) where
  L : α
  W : α
  V : α
  M : α
  el : α
  eh : α
  hl : α
  hu : α
  D : α
  w : α

def Panel.read (z : Panel Wire) : Panel ℝ :=
  ⟨z.L.value,z.W.value,z.V.value,z.M.value,z.el.value,z.eh.value,
   z.hl.value,z.hu.value,z.D.value,z.w.value⟩

structure Limits (g : Gauge ℝ) (b : Panel ℝ) : Prop where
  v0 : 0 ≤ b.V
  v1 : b.V ≤ b.M
  mp : 0 < b.M
  el0 : 0 ≤ b.el
  eh1 : b.eh ≤ 1
  e0 : b.el ≤ (1-g.U)*g.E+b.L
  e1 : (1-g.R)*g.F+b.W ≤ b.eh
  h0 : 0 < b.hl
  h1 : b.hu ≤ 1
  hl : b.hl ≤ (1-g.B)*(1-b.eh)
  hu : (1-g.b)*(1-b.el) ≤ b.hu
  d0 : 0 ≤ b.D
  du : (g.a+(1/96)^2*(1/96)^2)*(1-b.el)-b.V ≤ b.D
  wp : 0 ≤ b.w
  ws : b.D*(b.eh*(1-b.el)) ≤ (b.w)^2
  mm : 2*b.M ≤ (g.a)^2

open scoped Arithmetic in
def checkLimits (g : Gauge Wire) (b : Panel Wire) : Check :=
  (0 ≤ₒ b.V) &&ₒ
  (b.V ≤ₒ b.M) &&ₒ
  (0 <ₒ b.M) &&ₒ
  (0 ≤ₒ b.el) &&ₒ
  (b.eh ≤ₒ 1) &&ₒ
  (b.el ≤ₒ (1-g.U)*g.E+b.L) &&ₒ
  ((1-g.R)*g.F+b.W ≤ₒ b.eh) &&ₒ
  (0 <ₒ b.hl) &&ₒ
  (b.hu ≤ₒ 1) &&ₒ
  (b.hl ≤ₒ (1-g.B)*(1-b.eh)) &&ₒ
  ((1-g.b)*(1-b.el) ≤ₒ b.hu) &&ₒ
  (0 ≤ₒ b.D) &&ₒ
  ((g.a+sqr (1/96)*sqr (1/96))*(1-b.el)-b.V ≤ₒ b.D) &&ₒ
  (0 ≤ₒ b.w) &&ₒ
  (b.D*(b.eh*(1-b.el)) ≤ₒ sqr (b.w)) &&ₒ
  (2*b.M ≤ₒ sqr (g.a))

set_option maxHeartbeats 1500000 in
theorem Limits.sound (g : Gauge Wire) (b : Panel Wire) (a : (checkLimits g b).claim) :
    Limits g.read b.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩

structure Here (m r : ℕ) (b : Panel ℝ) (e v : ℝ) : Prop where
  low : b.L ≤ e-eMin (m+1) r
  high : e-eMin (m+1) r ≤ b.W
  vl : b.V ≤ v
  vu : v ≤ b.M

structure Ranges (g : Gauge ℝ) (b : Panel ℝ) (e h v D₀ : ℝ) : Prop where
  lim : Limits g b
  el : b.el ≤ e
  eh : e ≤ b.eh
  hl : b.hl ≤ h
  hu : h ≤ b.hu
  vl : b.V ≤ v
  vu : v ≤ b.M
  dn : 0 ≤ D₀
  du : D₀ ≤ b.D

structure Case (i m r : ℕ) (g : Gauge ℝ) (b : Panel ℝ) (M T : Row n)
    (G : Family n) (H : Row n → ℝ) : Prop where
  q : Scene m r M T G H
  p : InBand i m r g
  a : Ranges g b (excess r G H) (mean (r-1) H) (energy m r G H) (higherLoss m r G H)

end Test

#print axioms Test.Limits.sound
end Erdos1020.Slice.Traces.Low
