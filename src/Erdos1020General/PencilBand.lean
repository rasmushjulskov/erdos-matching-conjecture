import Erdos1020General.PencilForms

/-! Two dual quadratic forms eliminate both higher harmonic observations. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

structure Spectra where
  I : Sym
  N : Sym
  S : Sym

namespace Spectra

open Erdos1020.Slice.Traces.Pencil.Sym
variable {c d : ℝ} {a : Spectra} {C P Z : Sym}

def Banded (a : Spectra) (c d : ℝ) (C : Sym) : Prop :=
  ∀ x y, Band c d (C.quad x y - a.I.quad x y)
    (a.N.quad x y - a.I.quad x y) (a.S.quad x y - a.I.quad x y)

def lower (a : Spectra) (c : ℝ) (C : Sym) :=
  combine 1 a.N 1 (combine c C (-(1+c)) a.I)

def upper (a : Spectra) (c d : ℝ) (C : Sym) :=
  combine (-1) a.S 1 (combine (d-c) a.N 1 (combine (c*d) C (1-(d-c)-c*d) a.I))

theorem Banded.lower (h : a.Banded c d C) : (a.lower c C).Nonneg := by
  intro x y
  simp only [Spectra.lower,combine_quad]
  linarith only [(h x y).1]

theorem Banded.upper (h : a.Banded c d C) : (a.upper c d C).Nonneg := by
  intro x y
  simp only [Spectra.upper,combine_quad]
  linarith only [(h x y).2.2]

def lowerCost (c d : ℝ) (P Z : Sym) := combine (c-d) P (-1) Z
def returnI (c : ℝ) (P Z : Sym) := combine (1-c^2) P (1+c) Z
def returnC (c : ℝ) (P Z : Sym) := combine (c^2) P (-c) Z

theorem balance :
    (lowerCost c d P Z).charge (a.lower c C) + P.charge (a.upper c d C) =
      (returnI c P Z).charge a.I + (returnC c P Z).charge C -
        (P.charge a.S + Z.charge a.N) := by
  simp only [lowerCost,returnI,returnC,lower,upper,combine,Sym.charge]
  ring

theorem Banded.price (h : a.Banded c d C) (p : P.Pays) (q : (lowerCost c d P Z).Pays) :
    P.charge a.S + Z.charge a.N ≤ (returnI c P Z).charge a.I + (returnC c P Z).charge C := by
  have t := add_nonneg (q _ h.lower) (p _ h.upper)
  rw [balance] at t
  exact sub_nonneg.mp t

end Spectra

#print axioms Spectra.Banded.lower
#print axioms Spectra.Banded.upper
#print axioms Spectra.balance
#print axioms Spectra.Banded.price
end Erdos1020.Slice.Traces.Pencil
