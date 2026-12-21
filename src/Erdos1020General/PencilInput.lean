import Erdos1020General.PencilBand

/-! The four observations, the two spectral prices and the three local matrices. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

structure Point where
  b : ℝ
  B : ℝ
  rho : ℝ
  c : ℝ
  d : ℝ
  ell : ℝ
  upper : ℝ
  g : ℝ
  h : ℝ
  e : ℝ
  u : ℝ

def Point.A (s : Point) := 1-s.B
def Point.theta (s : Point) := s.upper - s.h

def Point.C (s : Point) : Sym :=
  let f := s.g*(1-s.g)
  let t := s.h*(1-s.g)
  let w := s.ell*s.h*(1-s.h)
  ⟨(s.A^2*f+2*s.A*s.B*t+s.B^2*w)/s.b^2,
    (s.A*(f-t)+s.B*(t-w))/s.b, f-2*t+w⟩

structure Control where
  l : ℝ
  t : ℝ
  w : ℝ
  p : Sym
  j : ℝ
  k : ℝ
  f : ℝ
  g : ℝ
  beta : ℝ
  gamma : ℝ
  cd : ℝ
  cv : ℝ

namespace Control

open Spectra
variable (a : Control) (s : Point)

def Z : Sym :=
  ⟨-2*s.b*a.f, -(1-s.c)*a.p.b - (a.w+a.k-s.B*a.j)/(1+s.c), -(1-s.c)*a.p.c⟩

def mCost := lowerCost s.c s.d a.p (a.Z s)

def r0 := (a.Z s).b + s.B*a.f + s.b*a.g - (a.beta+s.rho*s.b*a.gamma)/2
def r1 := s.B*a.g + (s.rho*s.A*a.gamma+(a.Z s).c)/2

def W : Block :=
  ⟨a.p,a.t-(1+s.rho*s.B)/2, a.w+s.rho*s.A*s.B/s.b/2,0,0,⟨a.l,0,0⟩⟩

def D0 : Block :=
  ⟨a.p,a.t+s.rho*s.A/2,a.w-s.rho*s.A^2/s.b/2,a.f,a.g,⟨a.l,a.j+s.u/2,a.cd⟩⟩

def V : Block :=
  ⟨a.p,a.t,a.w,a.r0 s,a.r1 s,⟨a.l,a.k+s.u/2,a.cv⟩⟩

def eta := s.h-a.l-(1-s.c^2)*a.p.a-(1+s.c)*(a.Z s).a-2*(a.t-s.b*a.j)

def fixed := (1-s.g)*a.cd + s.e*a.cv + a.beta*s.u*s.e + a.gamma*s.theta*s.e

def psi := (returnC s.c a.p (a.Z s)).charge s.C + a.fixed s

def slack (cap : ℝ) := cap*a.eta s - a.psi s

structure Strict : Prop where
  P : a.p.Strict
  lower : (a.mCost s).Strict
  shared : 0 < (a.W s).schur.a
  miss : 0 < (a.D0 s).schur.a
  missLast : 0 < (a.D0 s).lastMinor
  extra : 0 < (a.V s).schur.a
  extraLast : 0 < (a.V s).lastMinor
  beta : 0 < a.beta
  gamma : 0 < a.gamma
  eta : 0 < a.eta s

structure Valid : Prop where
  P : a.p.Pays
  lower : (a.mCost s).Pays
  shared : ∀ x y l, 0 ≤ (a.W s).quad x y l 0
  miss : ∀ x y l, 0 ≤ (a.D0 s).quad x y l 1
  extra : ∀ x y l, 0 ≤ (a.V s).quad x y l 1
  beta : 0 ≤ a.beta
  gamma : 0 ≤ a.gamma
  eta : 0 < a.eta s

variable {a s}

theorem Strict.valid (v : a.Strict s) : a.Valid s where
  P := v.P.pays
  lower := v.lower.pays
  shared := Block.short v.P v.shared
  miss x y l := Block.long v.P v.miss v.missLast x y l 1
  extra x y l := Block.long v.P v.extra v.extraLast x y l 1
  beta := v.beta.le
  gamma := v.gamma.le
  eta := v.eta

def net (a : Control) (s : Point) (t : Spectra) :=
  (a.l-s.h)*t.I.a + 2*(a.t-s.b*a.j)*t.I.a + 2*(a.w+a.k-s.B*a.j)*t.I.b +
    (a.p.charge t.S + (a.Z s).charge t.N) + a.fixed s

theorem eliminate (t : Spectra) (h : 0 < 1+s.c) :
    a.net s t - (a.p.charge t.S + (a.Z s).charge t.N) +
      ((returnI s.c a.p (a.Z s)).charge t.I + (returnC s.c a.p (a.Z s)).charge s.C) =
      a.psi s - a.eta s * t.I.a := by
  simp only [net,psi,returnI,eta,Sym.combine,Sym.charge,Z]
  rw [show (1+s.c)*(-(1-s.c)*a.p.b - (a.w+a.k-s.B*a.j)/(1+s.c)) =
      (1+s.c)*(-(1-s.c)*a.p.b) - (a.w+a.k-s.B*a.j) by
        rw [mul_sub,mul_div_cancel₀ _ h.ne']]
  ring

theorem Valid.cap {cap : ℝ} {t : Spectra} (v : a.Valid s) (h : 0 < 1+s.c)
    (b : t.Banded s.c s.d s.C) (w : 0 ≤ a.net s t) (u : 0 < a.slack s cap) :
    t.I.a < cap := by
  have l := b.price (Z := a.Z s) v.P v.lower
  have e := eliminate (a := a) t h
  apply lt_of_mul_lt_mul_left _ v.eta.le
  unfold slack at u
  linarith only [u,w,l,e]

end Control

#print axioms Control.Strict.valid
#print axioms Control.eliminate
#print axioms Control.Valid.cap
end Erdos1020.Slice.Traces.Pencil
