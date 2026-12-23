import Erdos1020General.MidEntry

/-! Tests for each mass and singleton interval before variance refinement. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
variable {κ n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
structure Signs (κ : ℕ) (b : Slab ℝ) (w : Rates ℝ) : Prop where
  L : 0 < b.L
  W : b.W < 1
  W0 : 0 < b.W
  LU : b.L ≤ b.W
  s : 0 ≤ b.s
  s1 : b.s ≤ 1
  S : 0 < b.S
  lo : 0 ≤ b.lo
  c : 0 < w.c
  top : 0 < w.top
  last : 0 < w.last
  M : 0 ≤ w.M
  q : 0 < w.q
  sb : 0 ≤ w.sb
  qs : 1/(κ:ℝ)*w.sb ≤ w.q
  up : 0 < w.rate
  u1 : w.rate ≤ 1
  A : 0 < w.A
  AL : (w.A)^2 ≤ b.L
  roof : 0 < w.roof

open scoped Arithmetic in
def checkSigns (κ : ℕ) (b : Slab Wire) (w : Rates Wire) : Check :=
  (0 <ₒ b.L) &&ₒ
  (b.W <ₒ 1) &&ₒ
  (0 <ₒ b.W) &&ₒ
  (b.L ≤ₒ b.W) &&ₒ
  (0 ≤ₒ b.s) &&ₒ
  (b.s ≤ₒ 1) &&ₒ
  (0 <ₒ b.S) &&ₒ
  (0 ≤ₒ b.lo) &&ₒ
  (0 <ₒ w.c) &&ₒ
  (0 <ₒ w.top) &&ₒ
  (0 <ₒ w.last) &&ₒ
  (0 ≤ₒ w.M) &&ₒ
  (0 <ₒ w.q) &&ₒ
  (0 ≤ₒ w.sb) &&ₒ
  (1/number κ*w.sb ≤ₒ w.q) &&ₒ
  (0 <ₒ w.rate) &&ₒ
  (w.rate ≤ₒ 1) &&ₒ
  (0 <ₒ w.A) &&ₒ
  (sqr (w.A) ≤ₒ b.L) &&ₒ
  (0 <ₒ w.roof)

set_option maxHeartbeats 1500000 in
theorem Signs.sound (κ : ℕ) (b : Slab Wire) (w : Rates Wire) (a : (checkSigns κ b w).claim) :
    Signs κ b.read w.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩

structure Initial (κ : ℕ) (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) : Prop where
  c : w.c ≤ 1/(1-(1-d.U)*d.E*(1-b.W))
  top : d.I*(b.W*(1-(1-d.U)*(1-b.W))/(1-(1-d.U)*d.F*(1-b.W))+(1/10)*(1-d.b)/d.E) ≤ w.top
  last : w.top ≤ w.last ∨ b.W*b.S*d.I/d.E ≤ w.last
  M : d.F/(1-d.F) ≤ w.M ∨ (d.J*(1-b.s)+d.K*(w.top/b.L) ≤ w.M ∨ d.J*(1-b.s)+d.K*(b.S/d.T₁) ≤ w.M)
  q : w.q ≤ d.xi₀-b.W*(1/d.R+w.M)
  sb : 13/250*(1-d.b)/(1-d.F) ≤ w.sb
  cost : 1+(1+(1/(κ:ℝ))^2)*(d.C+d.C₁*(1/w.rate-1))*(1+(w.rate-1)*b.s) ≤ w.cost

open scoped Arithmetic in
def checkInitial (κ : ℕ) (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) : Check :=
  (w.c ≤ₒ 1/(1-(1-d.U)*d.E*(1-b.W))) &&ₒ
  (d.I*(b.W*(1-(1-d.U)*(1-b.W))/(1-(1-d.U)*d.F*(1-b.W))+(1/10)*(1-d.b)/d.E) ≤ₒ w.top) &&ₒ
  (w.top ≤ₒ w.last ||ₒ b.W*b.S*d.I/d.E ≤ₒ w.last) &&ₒ
  (d.F/(1-d.F) ≤ₒ w.M ||ₒ (d.J*(1-b.s)+d.K*(w.top/b.L) ≤ₒ w.M ||ₒ d.J*(1-b.s)+d.K*(b.S/d.T₁) ≤ₒ w.M)) &&ₒ
  (w.q ≤ₒ d.xi₀-b.W*(1/d.R+w.M)) &&ₒ
  (13/250*(1-d.b)/(1-d.F) ≤ₒ w.sb) &&ₒ
  (1+(1+sqr (1/number κ))*(d.C+d.C₁*(1/w.rate-1))*(1+(w.rate-1)*b.s) ≤ₒ w.cost)

set_option maxHeartbeats 1500000 in
theorem Initial.sound (κ : ℕ) (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) (a : (checkInitial κ d b w).claim) :
    Initial κ d.read b.read w.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

#print axioms Signs.sound
#print axioms Initial.sound
end Erdos1020.Slice.Traces.Outer.Test.Mid
