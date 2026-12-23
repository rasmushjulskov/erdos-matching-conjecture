import Erdos1020General.MidCash

/-! One step improves the correlation and the variance from the values that the preceding steps proved. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc
variable {κ n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

structure Pulse (κ : ℕ) (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (u g : ℝ) (s : Step ℝ) : Prop where
  v : 0 ≤ u
  B : 0 ≤ s.B
  pos : 0 < s.G
  gamma : 0 < s.gamma
  front : (1-b.L)*w.roof-g^2 ≤ s.B^2*w.roof
  res : w.cost-d.om*w.q^2*d.R*u ≤ s.G^2
  gain : s.gamma ≤ d.om/d.R*(1-1/(κ:ℝ)*w.sb/w.q)-1/(κ:ℝ)/(d.R*w.q)*
    (d.xi*w.M/(4*d.T₀)+s.B*(s.G+1/(κ:ℝ)*d.xi/(2*w.A))/d.om)
  raise : s.nu ≤ u ∨ s.nu*(1-b.L) ≤ s.gamma^2

open scoped Arithmetic in
def checkPulse (κ : ℕ) (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (u g : Wire)
    (s : Step Wire) : Check :=
  (0 ≤ₒ u) &&ₒ
  (0 ≤ₒ s.B) &&ₒ
  (0 <ₒ s.G) &&ₒ
  (0 <ₒ s.gamma) &&ₒ
  ((1-b.L)*w.roof-sqr g ≤ₒ sqr s.B*w.roof) &&ₒ
  (w.cost-d.om*sqr w.q*d.R*u ≤ₒ sqr s.G) &&ₒ
  (s.gamma ≤ₒ d.om/d.R*(1-1/number κ*w.sb/w.q)-1/number κ/(d.R*w.q)*
    (d.xi*w.M/(4*d.T₀)+s.B*(s.G+1/number κ*d.xi/(2*w.A))/d.om)) &&ₒ
  (s.nu ≤ₒ u ||ₒ s.nu*(1-b.L) ≤ₒ sqr s.gamma)

set_option maxHeartbeats 1500000 in
theorem Pulse.sound {κ : ℕ} {d : Rank Wire} {b : Slab Wire} {w : Rates Wire} {u g : Wire}
    {s : Step Wire} (h : (checkPulse κ d b w u g s).code = true) :
    Pulse κ d.read b.read w.read u.value g.value s.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := (checkPulse κ d b w u g s).sound h
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

/-- Follow the steps and pass the last proved values to a final test. -/
def route (κ : ℕ) (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (last : Wire → Wire → Check)
    (u g : Wire) : List (Step ℕ) → Bool
  | [] => (last u g).code
  | s::ss => (checkPulse κ d b w u g (s.map rounded)).code &&
      route κ d b w last (s.map rounded).nu (s.map rounded).gamma ss

#print axioms Pulse.sound
end Erdos1020.Slice.Traces.Outer.Test.Mid
