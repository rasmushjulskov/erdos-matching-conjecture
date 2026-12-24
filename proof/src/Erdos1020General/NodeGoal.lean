import Erdos1020General.NodeData

/-! The complete scalar obligation. Only the perturbed point needs to belong to the positive half-line. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

def chord (n : ℕ) (z c : ℝ) :=
  ((p.C-c)*p.F n z (-p.d)+(c+p.d)*p.F n z p.C)/p.B

def H (n : ℕ) (z c : ℝ) :=
  p.chord n z c+(c+p.d)*(c-p.C)*(p.A n z-c*p.T n z)

def K (n : ℕ) (b c γ : ℝ) :=
  (2*max p.κ 0+b)*p.T n 0 +
    max ((9*p.a+(9+γ)*(p.a+p.C)+c)*p.T n 0/4)
      (p.kl n 0/2+2*(p.a+p.C)*p.T n 0)

structure At (p : Data) (n : ℕ) (z : ℝ) : Prop where
  constant : 1-p.eta n ≤ p.tau * (p.H n z 0+p.j*p.v*p.A n z)
  beta0 : 0 ≤ p.beta n z
  beta : p.beta n z ≤ p.beta n 0
  t0 : 0 ≤ p.T n z
  t : p.T n z ≤ p.T n 0
  zt : z*p.T n z ≤ (p.a+p.C)*p.T n 0
  left : -p.d*p.T n 0 ≤ p.A n z-p.beta n z
  right : p.A n z-p.beta n z ≤ max p.κ 0*p.T n 0
  stability : ∀ {q c b u γ : ℝ}, 0 ≤ z+q → |c| ≤ b → 0 ≤ u → 0 ≤ γ → q ≤ u+γ*z →
    p.H n z c+p.line n z c*(q-c)-p.K n b u γ*(q-c)^2 ≤ (p.theta z-c)*p.phi n (z+q)

def Valid (n : ℕ) := ∀ z : ℝ, 0 ≤ z → p.At n z

end Data

#print axioms Data.At
#print axioms Data.Valid
end Erdos1020.Slice.Traces.Peak.Nodes
