import Erdos1020General.OuterSlots

/-! Rational inputs for each rank range, mass interval and variance case. All estimates are rechecked. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

structure Rank (α : Type) where
  R : α
  U : α
  I : α
  E : α
  F : α
  om : α
  b : α
  C : α
  C₁ : α
  J : α
  K : α
  xi : α
  xi₀ : α
  T₀ : α
  T₁ : α
  D : α
  fr : α
  A : α
  zf : α

def Rank.read (z : Rank Wire) : Rank ℝ :=
  ⟨z.R.value,z.U.value,z.I.value,z.E.value,z.F.value,z.om.value,
   z.b.value,z.C.value,z.C₁.value,z.J.value,z.K.value,z.xi.value,
   z.xi₀.value,z.T₀.value,z.T₁.value,z.D.value,z.fr.value,z.A.value,
   z.zf.value⟩

structure Slab (α : Type) where
  L : α
  W : α
  s : α
  S : α
  lo : α
  hi : α

def Slab.read (z : Slab Wire) : Slab ℝ :=
  ⟨z.L.value,z.W.value,z.s.value,z.S.value,z.lo.value,z.hi.value⟩

structure Rates (α : Type) where
  c : α
  top : α
  last : α
  M : α
  q : α
  sb : α
  rate : α
  cost : α
  A : α
  B : α

def Rates.read (z : Rates Wire) : Rates ℝ :=
  ⟨z.c.value,z.top.value,z.last.value,z.M.value,z.q.value,z.sb.value,
   z.rate.value,z.cost.value,z.A.value,z.B.value⟩

structure Boost (α : Type) where
  G : α
  gamma : α
  nu : α

def Boost.read (z : Boost Wire) : Boost ℝ :=
  ⟨z.G.value,z.gamma.value,z.nu.value⟩

structure Root (α : Type) where
  G : α
  gamma : α
  zz : α
  z₀ : α
  v : α
  h : α
  h₂ : α
  a : α
  eta : α

def Root.read (z : Root Wire) : Root ℝ :=
  ⟨z.G.value,z.gamma.value,z.zz.value,z.z₀.value,z.v.value,z.h.value,
   z.h₂.value,z.a.value,z.eta.value⟩

structure Entry where
  d : Rank Wire
  b : Slab Wire
  w : Rates Wire
  f : List (Boost Wire)
  y : Root Wire
  q : Quota Wire

def Entry.window (e : Entry) : Window Wire :=
  ⟨e.d.R,e.d.I,e.d.E,e.d.F,e.b.S,e.b.W,e.w.last,e.y.eta⟩

def Assignment (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (y : Root ℝ) : Window ℝ :=
  ⟨d.R,d.I,d.E,d.F,b.S,b.W,w.last,y.eta⟩

def Fits (b : Slab ℝ) (v : Report) :=
  b.L ≤ v.w ∧ v.w ≤ b.W ∧ b.s ≤ v.s ∧ v.s ≤ b.S

def RangeAt (b : Slab ℝ) (r : ℕ) (v : Report) (V : ℝ) :=
  b.lo*(R r*v.w) ≤ V ∧ (b.hi = 0 ∨ V ≤ b.hi*(R r*v.w))

def PriceBound (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (y : Root ℝ) (q : Quota ℝ) :=
  ∀ x h : ℝ, Fees (Assignment d b w y) x h → Offered q (Assignment d b w y) x h

theorem offers {e : Entry} {zs : List Slot} (p : 0 < e.w.last.value)
    (t : run e.q e.window zs = true) :
    PriceBound e.d.read e.b.read e.w.read e.y.read (values e.q) :=
  fun _ _ f => run_ok (b := e.window) f t p

end Test

#print axioms Test.offers
end Erdos1020.Slice.Traces.Outer
