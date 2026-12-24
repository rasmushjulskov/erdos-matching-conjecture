import Erdos1020General.MidExtent
import Erdos1020General.OuterBands

/-! Rational endpoint tests shared by all boxes in one rank range. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
variable {κ n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
structure Edges (κ i : ℕ) (d : Rank ℝ) : Prop where
  rp : 0 < d.R
  ur : d.R ≤ d.U
  up : d.U ≤ 1
  ra : d.R ≤ 1-1/(i:ℝ)
  inc : 1+1/(κ:ℝ)/((i:ℝ)-1) ≤ d.I
  ep : 0 < d.E
  ef : d.E ≤ d.F
  f1 : d.F < 1
  pair : 0 < 1-2*d.F
  double : 0 < 1-(1+d.U)*d.F
  ip : 0 < d.I
  om : 0 < d.om
  omR : d.om ≤ d.R-1/(κ:ℝ)*(1-d.R)
  x : 1/(κ:ℝ) < d.R
  fe : (finite κ i).value ≤ d.F

open scoped Arithmetic in
def checkEdges (κ i : ℕ) (d : Rank Wire) : Check :=
  (0 <ₒ d.R) &&ₒ
  (d.R ≤ₒ d.U) &&ₒ
  (d.U ≤ₒ 1) &&ₒ
  (d.R ≤ₒ 1-1/(number i)) &&ₒ
  (1+1/number κ/((number i)-1) ≤ₒ d.I) &&ₒ
  (0 <ₒ d.E) &&ₒ
  (d.E ≤ₒ d.F) &&ₒ
  (d.F <ₒ 1) &&ₒ
  (0 <ₒ 1-2*d.F) &&ₒ
  (0 <ₒ 1-(1+d.U)*d.F) &&ₒ
  (0 <ₒ d.I) &&ₒ
  (0 <ₒ d.om) &&ₒ
  (d.om ≤ₒ d.R-1/number κ*(1-d.R)) &&ₒ
  (1/number κ <ₒ d.R) &&ₒ
  ((finite κ i) ≤ₒ d.F)

set_option maxHeartbeats 1500000 in
theorem Edges.sound (κ : ℕ) (i : ℕ) (d : Rank Wire) (a : (checkEdges κ i d).claim) :
    Edges κ i d.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩

structure Columns (κ i : ℕ) (d : Rank ℝ) : Prop where
  bp : 0 < d.b
  bet : d.b ≤ d.R*d.E/(1-(1-d.R)*d.E)
  C : ((1/d.b-1)/(1-1/(κ:ℝ))+d.U/(1-1/(κ:ℝ)*d.U))/(1-1/(κ:ℝ)) ≤ d.C
  C1 : d.xi/(1-1/(κ:ℝ))^2 ≤ d.C₁
  j1 : d.F/(1-(1+d.U)*d.F) ≤ d.J
  j2 : d.F*(1-(1-d.U)/d.U)/(1-2*d.F) ≤ d.J
  k : d.F/(((i:ℝ)-1)-1/(κ:ℝ)*(((i:ℝ)-1)-1)) ≤ d.K
  xi : 1+(1-d.E)/((i:ℝ)-1) ≤ d.xi
  x0 : d.xi₀ ≤ 1+(1-d.F)*(1-d.U)/d.U
  t0 : d.T₀ ≤ (1-d.F)/d.U
  t1 : d.T₁ ≤ d.E/d.I
  D : d.D ≤ (1-1/((i:ℝ)-1))*d.E
  fr : 1+1/(κ:ℝ)*d.R/d.om ≤ d.fr
  A : (1-d.E)/d.R ≤ d.A
  z1 : d.A/d.T₁ ≤ d.zf
  z2 : d.A/(d.D*(d.A+d.T₁)) ≤ d.zf

open scoped Arithmetic in
def checkColumns (κ i : ℕ) (d : Rank Wire) : Check :=
  (0 <ₒ d.b) &&ₒ
  (d.b ≤ₒ d.R*d.E/(1-(1-d.R)*d.E)) &&ₒ
  (((1/d.b-1)/(1-1/number κ)+d.U/(1-1/number κ*d.U))/(1-1/number κ) ≤ₒ d.C) &&ₒ
  (d.xi/sqr (1-1/number κ) ≤ₒ d.C₁) &&ₒ
  (d.F/(1-(1+d.U)*d.F) ≤ₒ d.J) &&ₒ
  (d.F*(1-(1-d.U)/d.U)/(1-2*d.F) ≤ₒ d.J) &&ₒ
  (d.F/(((number i)-1)-1/number κ*(((number i)-1)-1)) ≤ₒ d.K) &&ₒ
  (1+(1-d.E)/((number i)-1) ≤ₒ d.xi) &&ₒ
  (d.xi₀ ≤ₒ 1+(1-d.F)*(1-d.U)/d.U) &&ₒ
  (d.T₀ ≤ₒ (1-d.F)/d.U) &&ₒ
  (d.T₁ ≤ₒ d.E/d.I) &&ₒ
  (d.D ≤ₒ (1-1/((number i)-1))*d.E) &&ₒ
  (1+1/number κ*d.R/d.om ≤ₒ d.fr) &&ₒ
  ((1-d.E)/d.R ≤ₒ d.A) &&ₒ
  (d.A/d.T₁ ≤ₒ d.zf) &&ₒ
  (d.A/(d.D*(d.A+d.T₁)) ≤ₒ d.zf)

set_option maxHeartbeats 1500000 in
theorem Columns.sound (κ : ℕ) (i : ℕ) (d : Rank Wire) (a : (checkColumns κ i d).claim) :
    Columns κ i d.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩

#print axioms Edges.sound
#print axioms Columns.sound
end Erdos1020.Slice.Traces.Outer.Test.Mid
