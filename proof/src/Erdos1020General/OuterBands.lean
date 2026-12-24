import Erdos1020General.OuterExtent

/-! Rational endpoint tests shared by all boxes in one rank range. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

structure Edges (i : ℕ) (d : Rank ℝ) : Prop where
  rp : 0 < d.R
  ur : d.R ≤ d.U
  up : d.U ≤ 1
  ra : d.R ≤ 1-1/(i:ℝ)
  inc : 1+1/96/((i:ℝ)-1) ≤ d.I
  ep : 0 < d.E
  ef : d.E ≤ d.F
  f1 : d.F < 1
  pair : 0 < 1-2*d.F
  double : 0 < 1-(1+d.U)*d.F
  ip : 0 < d.I
  om : 0 < d.om
  omR : d.om ≤ d.R-1/96*(1-d.R)
  x : 1/96 < d.R
  fe : (finite i).value ≤ d.F

open scoped Arithmetic in
def checkEdges (i : ℕ) (d : Rank Wire) : Check :=
  (0 <ₒ d.R) &&ₒ
  (d.R ≤ₒ d.U) &&ₒ
  (d.U ≤ₒ 1) &&ₒ
  (d.R ≤ₒ 1-1/(number i)) &&ₒ
  (1+1/96/((number i)-1) ≤ₒ d.I) &&ₒ
  (0 <ₒ d.E) &&ₒ
  (d.E ≤ₒ d.F) &&ₒ
  (d.F <ₒ 1) &&ₒ
  (0 <ₒ 1-2*d.F) &&ₒ
  (0 <ₒ 1-(1+d.U)*d.F) &&ₒ
  (0 <ₒ d.I) &&ₒ
  (0 <ₒ d.om) &&ₒ
  (d.om ≤ₒ d.R-1/96*(1-d.R)) &&ₒ
  (1/96 <ₒ d.R) &&ₒ
  ((finite i) ≤ₒ d.F)

set_option maxHeartbeats 1500000 in
theorem Edges.sound (i : ℕ) (d : Rank Wire) (a : (checkEdges i d).claim) :
    Edges i d.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩

structure Columns (i : ℕ) (d : Rank ℝ) : Prop where
  bp : 0 < d.b
  bet : d.b ≤ d.R*d.E/(1-(1-d.R)*d.E)
  C : ((1/d.b-1)/(1-1/96)+d.U/(1-1/96*d.U))/(1-1/96) ≤ d.C
  C1 : d.xi/(1-1/96)^2 ≤ d.C₁
  j1 : d.F/(1-(1+d.U)*d.F) ≤ d.J
  j2 : d.F*(1-(1-d.U)/d.U)/(1-2*d.F) ≤ d.J
  k : d.F/(((i:ℝ)-1)-1/96*(((i:ℝ)-1)-1)) ≤ d.K
  xi : 1+(1-d.E)/((i:ℝ)-1) ≤ d.xi
  x0 : d.xi₀ ≤ 1+(1-d.F)*(1-d.U)/d.U
  t0 : d.T₀ ≤ (1-d.F)/d.U
  t1 : d.T₁ ≤ d.E/d.I
  D : d.D ≤ (1-1/((i:ℝ)-1))*d.E
  fr : 1+1/96*d.R/d.om ≤ d.fr
  A : (1-d.E)/d.R ≤ d.A
  z1 : d.A/d.T₁ ≤ d.zf
  z2 : d.A/(d.D*(d.A+d.T₁)) ≤ d.zf

open scoped Arithmetic in
def checkColumns (i : ℕ) (d : Rank Wire) : Check :=
  (0 <ₒ d.b) &&ₒ
  (d.b ≤ₒ d.R*d.E/(1-(1-d.R)*d.E)) &&ₒ
  (((1/d.b-1)/(1-1/96)+d.U/(1-1/96*d.U))/(1-1/96) ≤ₒ d.C) &&ₒ
  (d.xi/sqr (1-1/96) ≤ₒ d.C₁) &&ₒ
  (d.F/(1-(1+d.U)*d.F) ≤ₒ d.J) &&ₒ
  (d.F*(1-(1-d.U)/d.U)/(1-2*d.F) ≤ₒ d.J) &&ₒ
  (d.F/(((number i)-1)-1/96*(((number i)-1)-1)) ≤ₒ d.K) &&ₒ
  (1+(1-d.E)/((number i)-1) ≤ₒ d.xi) &&ₒ
  (d.xi₀ ≤ₒ 1+(1-d.F)*(1-d.U)/d.U) &&ₒ
  (d.T₀ ≤ₒ (1-d.F)/d.U) &&ₒ
  (d.T₁ ≤ₒ d.E/d.I) &&ₒ
  (d.D ≤ₒ (1-1/((number i)-1))*d.E) &&ₒ
  (1+1/96*d.R/d.om ≤ₒ d.fr) &&ₒ
  ((1-d.E)/d.R ≤ₒ d.A) &&ₒ
  (d.A/d.T₁ ≤ₒ d.zf) &&ₒ
  (d.A/(d.D*(d.A+d.T₁)) ≤ₒ d.zf)

set_option maxHeartbeats 1500000 in
theorem Columns.sound (i : ℕ) (d : Rank Wire) (a : (checkColumns i d).claim) :
    Columns i d.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩

structure Positive (d : Rank ℝ) : Prop where
  C : 0 < d.C
  C₁ : 0 < d.C₁
  J : 0 < d.J
  K : 0 < d.K
  xi : 0 < d.xi
  T₀ : 0 < d.T₀
  T₁ : 0 < d.T₁
  D : 0 < d.D
  fr : 0 < d.fr
  A : 0 < d.A
  zf : 0 < d.zf

open scoped Arithmetic in
def checkPositive (d : Rank Wire) : Check :=
  (0 <ₒ d.C) &&ₒ
  (0 <ₒ d.C₁) &&ₒ
  (0 <ₒ d.J) &&ₒ
  (0 <ₒ d.K) &&ₒ
  (0 <ₒ d.xi) &&ₒ
  (0 <ₒ d.T₀) &&ₒ
  (0 <ₒ d.T₁) &&ₒ
  (0 <ₒ d.D) &&ₒ
  (0 <ₒ d.fr) &&ₒ
  (0 <ₒ d.A) &&ₒ
  (0 <ₒ d.zf)

set_option maxHeartbeats 1500000 in
theorem Positive.sound (d : Rank Wire) (a : (checkPositive d).claim) :
    Positive d.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

end Test

#print axioms Test.Edges.sound
#print axioms Test.Columns.sound
#print axioms Test.Positive.sound
end Erdos1020.Slice.Traces.Outer
