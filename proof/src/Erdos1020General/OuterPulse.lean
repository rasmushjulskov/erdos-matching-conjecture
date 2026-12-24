import Erdos1020General.OuterCash

/-! Verify the proposed signal and each iteration of the variance lower bound. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

structure Pulse (d : Rank ℝ) (w : Rates ℝ) (u : ℝ) (G : ℝ) (g : ℝ) : Prop where
  v : 0 ≤ u
  pos : 0 < G
  gamma : 0 < g
  res : w.cost-d.om*(w.q)^2*d.R*u ≤ (G)^2
  gain : g ≤ d.om/d.R*(1-1/96*w.sb/w.q)-1/96/(d.R*w.q)*(d.xi*w.M/(4*d.T₀)+w.B*(G+1/96*d.xi/(2*w.A))/d.om)

open scoped Arithmetic in
def checkPulse (d : Rank Wire) (w : Rates Wire) (u : Wire) (G : Wire) (g : Wire) : Check :=
  (0 ≤ₒ u) &&ₒ
  (0 <ₒ G) &&ₒ
  (0 <ₒ g) &&ₒ
  (w.cost-d.om*sqr (w.q)*d.R*u ≤ₒ sqr (G)) &&ₒ
  (g ≤ₒ d.om/d.R*(1-1/96*w.sb/w.q)-1/96/(d.R*w.q)*(d.xi*w.M/(4*d.T₀)+w.B*(G+1/96*d.xi/(2*w.A))/d.om))

set_option maxHeartbeats 1500000 in
theorem Pulse.sound (d : Rank Wire) (w : Rates Wire) (u : Wire) (G : Wire) (g : Wire) (a : (checkPulse d w u G g).claim) :
    Pulse d.read w.read u.value G.value g.value := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := a
  exact ⟨h0,h1,h2,h3,h4⟩

structure Ready (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (u : ℝ) (s : Boost ℝ) : Prop where
  step : Pulse d w u s.G s.gamma
  raise : s.nu ≤ u ∨ s.nu*(1-b.L) ≤ s.gamma^2

open scoped Arithmetic in
def checkReady (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (u : Wire) (s : Boost Wire) : Check :=
  checkPulse d w u s.G s.gamma &&ₒ (s.nu ≤ₒ u ||ₒ s.nu*(1-b.L) ≤ₒ sqr s.gamma)

def route (d : Rank Wire) (b : Slab Wire) (w : Rates Wire)
    (u : Wire) (q : Quota Wire) : List (Boost Wire) → Bool
  | [] => (q.nu ≤ₒ u).code
  | s::ss => (checkReady d b w u s).code && route d b w s.nu q ss

theorem ready {d : Rank Wire} {b : Slab Wire} {w : Rates Wire} {u : Wire} {s : Boost Wire}
    (h : (checkReady d b w u s).code = true) : Ready d.read b.read w.read u.value s.read :=
  ⟨Pulse.sound _ _ _ _ _ ((checkReady d b w u s).sound h).1,
    ((checkReady d b w u s).sound h).2⟩

end Test

#print axioms Test.Pulse.sound
#print axioms Test.ready
end Erdos1020.Slice.Traces.Outer
