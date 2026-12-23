import Erdos1020General.OuterEntry

/-! Data for one box. All numbers are natural numbers over a fixed
denominator. The checks recompute every bound that uses them. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc
variable {α β : Type}

/-- Bounds for one box. The last field bounds the normalized variance from above. -/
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
  roof : α

def Rates.map (f : α → β) (z : Rates α) : Rates β :=
  ⟨f z.c,f z.top,f z.last,f z.M,f z.q,f z.sb,f z.rate,f z.cost,f z.A,f z.roof⟩

/-- One improvement of the correlation and the variance. -/
structure Step (α : Type) where
  B : α
  G : α
  gamma : α
  nu : α

def Step.map (f : α → β) (z : Step α) : Step β := ⟨f z.B,f z.G,f z.gamma,f z.nu⟩

/-- Multipliers on one interval of the ratio of the largest label to `T`. -/
structure Strip (α : Type) where
  t1 : α
  al : α
  mu : α
  tau : α
  u : α
  sg : α
  t : α

def Strip.map (f : α → β) (z : Strip α) : Strip β :=
  ⟨f z.t1,f z.al,f z.mu,f z.tau,f z.u,f z.sg,f z.t⟩

/-- An interval of the lower singleton probability with two prices at its ends. -/
structure Slot (α : Type) where
  hi : α
  P0 : α
  P1 : α

def Slot.map (f : α → β) (z : Slot α) : Slot β := ⟨f z.hi,f z.P0,f z.P1⟩

structure Piece where
  z : Slot ℕ
  chord : List (Bool × Strip ℕ)

structure Entry where
  w : Rates ℕ
  f : List (Step ℕ)
  y : Root ℕ
  q : Quota ℕ
  zs : List Piece

def rankMap (f : α → β) (z : Rank α) : Rank β :=
  ⟨f z.R,f z.U,f z.I,f z.E,f z.F,f z.om,f z.b,f z.C,f z.C₁,f z.J,f z.K,f z.xi,f z.xi₀,
   f z.T₀,f z.T₁,f z.D,f z.fr,f z.A,f z.zf⟩

def rootMap (f : α → β) (z : Root α) : Root β :=
  ⟨f z.G,f z.gamma,f z.zz,f z.z₀,f z.v,f z.h,f z.h₂,f z.a,f z.eta⟩

def quotaMap (f : α → β) (z : Quota α) : Quota β :=
  ⟨f z.nu,f z.d0,f z.eps,f z.beta,f z.err,f z.lam,f z.Z,f z.extra,f z.f,f z.mass,f z.b,f z.cap⟩

def fine (i : ℕ) : Wire := exact i 10000

abbrev Rates.read (z : Rates Wire) : Rates ℝ := z.map Link.value
abbrev Step.read (z : Step Wire) : Step ℝ := z.map Link.value
abbrev Strip.read (z : Strip Wire) : Strip ℝ := z.map Link.value
abbrev Slot.read (z : Slot Wire) : Slot ℝ := z.map Link.value

def window (d : Rank α) (b : Slab α) (w : Rates α) (y : Root α) : Window α :=
  ⟨d.R,d.I,d.E,d.F,b.S,b.W,w.last,y.eta⟩

#print axioms window
end Erdos1020.Slice.Traces.Outer.Test.Mid
