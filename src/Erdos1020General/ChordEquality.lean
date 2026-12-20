import Erdos1020General.SliceStars

/-! The equality hypotheses concern only the deletion at kr points.
The link and all later sections will follow by insertion and counting. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r q : ℕ} {F : Family n}

def Clique (q r : ℕ) (F : Family n) : Prop :=
  ∃ S : Finset (Fin n), S.card = q ∧ ∀ X, X ∈ F ↔ X ⊆ S ∧ X.card = r

def Model (k r : ℕ) (F : Family n) : Prop :=
  Clique (k*r-1) r F ∨ IsStar k r F

def TightChord (k r q : ℕ) : Prop :=
  ∀ G H : Family q, IsLeftShifted G → (∀ X ∈ G, X.card = r) →
    IsLeftShifted H → H ⊆ eligible k r G →
    G.card * star q (k-1) (r-1) + H.card * (q-(k-1)).choose r =
      q.choose r * star q (k-1) (r-1) → G = layer q r ∨ IsStar k r G

def Reverse (n k r : ℕ) : Prop :=
  ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
    ∀ i j : Fin n, i < j → Model k r (𝓒 {i} {j} F) → Model k r F

def Statement (n k r : ℕ) : Prop :=
  ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
    F.card = emcBound n r k → Model k r F

def AtEquality (k r q c p : ℕ) (F : Family n) : Prop :=
  (c+p)*F.card = c*q.choose r + p*star n (k-1) r →
    (p = 0 ∧ Clique q r F) ∨ (c = 0 ∧ IsStar k r F)

def Tower (n k d q : ℕ) (F : Family (n+1)) : Prop :=
  ∃ c p : ℕ, 0 < c+p ∧
    (c+p) * (part F false).card ≤ c * q.choose (d+2) + p * star n (k-1) (d+2) ∧
    (c+p) * (part F true).card ≤ p * star n (k-1) (d+1) ∧
    AtEquality k (d+2) q c p F

end Erdos1020.Rigidity
