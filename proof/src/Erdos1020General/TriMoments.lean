import Erdos1020General.TriSwaps
import Erdos1020General.TriForm

/-! Expansion of every mean of a product in the positive degrees, on one fixed
arrangement of three rows and two spare slots. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type} [Fintype α] [DecidableEq α] {r d : ℕ}

/-- Three rows of `r-1` slots and two spare slots. -/
structure Slots (r : ℕ) (A0 A1 A2 : Finset α) (u v : α) : Prop where
  c0 : A0.card + 1 = r
  c1 : A1.card + 1 = r
  c2 : A2.card + 1 = r
  d01 : Disjoint A0 A1
  d02 : Disjoint A0 A2
  d12 : Disjoint A1 A2
  uv : u ≠ v
  (u0 : u ∉ A0) (u1 : u ∉ A1) (u2 : u ∉ A2) (v0 : v ∉ A0) (v1 : v ∉ A1) (v2 : v ∉ A2)

/-- The means of the certificate. The pair `gh` uses rows 0 and 1, the pair `hh`
uses rows 1 and 2. -/
def mom (g h : Finset α → ℝ) (A0 A1 A2 : Finset α) (u v : α) : Mom where
  g := E fun π => g (pl (insert u A0) π)
  h := E fun π => h (pl A1 π)
  gg := E fun π => g (pl (insert u A0) π) * g (pl (insert v A1) π)
  gh := E fun π => g (pl (insert u A0) π) * h (pl A1 π)
  hh := E fun π => h (pl A1 π) * h (pl A2 π)
  same := E fun π => g (pl (insert u A0) π) * g (pl (insert v A0) π)
  spare := E fun π => g (pl (insert u A0) π) * g (pl (insert u A1) π)
  a2 := E fun π => g (pl (insert u A0) π) * g (pl (insert v A1) π) * h (pl A0 π)
  a3 := E fun π => g (pl (insert u A0) π) * g (pl (insert v A1) π) * h (pl A2 π)
  a4 := E fun π => g (pl (insert u A0) π) * g (pl (insert v A1) π) * g (pl (insert u A2) π)
  b2 := E fun π => g (pl (insert u A0) π) * h (pl A1 π) * h (pl A0 π)
  b4 := E fun π => g (pl (insert u A0) π) * h (pl A1 π) * h (pl A2 π)
  b5 := E fun π => g (pl (insert u A0) π) * h (pl A1 π) * g (pl (insert v A1) π)
  b6 := E fun π => g (pl (insert u A0) π) * h (pl A1 π) * g (pl (insert v A2) π)
  c2 := E fun π => h (pl A1 π) * h (pl A2 π) * h (pl A0 π)
  c3 := E fun π => h (pl A1 π) * h (pl A2 π) * g (pl (insert v A1) π)
  c4 := E fun π => h (pl A1 π) * h (pl A2 π) * g (pl (insert u A0) π)

theorem E_card (f : Finset α → ℝ) {A B : Finset α} (h : A.card = B.card) :
    E (fun π => f (pl A π)) = E fun π => f (pl B π) := by
  simpa using E_pair f (fun _ => 1) (A := A) (B := ∅) (A' := B) (B' := ∅) h rfl (by simp)

theorem P_slots (B C : Finset α) (c : Finset α → ℝ) (σ π : Equiv.Perm α) :
    P B C c (π * σ) = P (pl B σ) (pl C σ) c π := by
  unfold P
  rw [sum_pl, card_pl]
  congr 1
  exact sum_congr rfl fun i _ => by rw [L, L, pl_mul, pl_insert]

theorem M_slots (B C : Finset α) (c : Finset α → ℝ) (σ π : Equiv.Perm α) :
    M r B C d c (π * σ) = M r (pl B σ) (pl C σ) d c π := by
  unfold M
  rw [P_slots, show T B c (π * σ) = P B Bᶜ c (π * σ) from rfl, P_slots, pl_compl]; rfl

namespace Slots
variable {A0 A1 A2 : Finset α} {u v : α} (S : Slots r A0 A1 A2 u v)
include S
theorem x : (insert u A0).card = r := by rw [card_insert_of_notMem S.u0, S.c0]
theorem y : (insert v A1).card = r := by rw [card_insert_of_notMem S.v1, S.c1]
theorem z : (insert v A2).card = r := by rw [card_insert_of_notMem S.v2, S.c2]
theorem vx : v ∉ insert u A0 := by simp [S.uv.symm, S.v0]
theorem w : (insert v (insert u A0)).card = r+1 := by rw [card_insert_of_notMem S.vx, S.x]
theorem xy : Disjoint (insert u A0) (insert v A1) := by
  simp [S.uv.symm, S.u1, S.v0, S.d01, disjoint_insert_left, disjoint_insert_right]
theorem x1 : Disjoint (insert u A0) A1 := by simp [S.u1, S.d01, disjoint_insert_left]
theorem x2 : Disjoint (insert u A0) A2 := by simp [S.u2, S.d02, disjoint_insert_left]
theorem y2 : Disjoint (insert v A1) A2 := by simp [S.v2, S.d12, disjoint_insert_left]
theorem xz : Disjoint (insert u A0) (insert v A2) := by
  simp [S.uv.symm, S.u2, S.v0, S.d02, disjoint_insert_left, disjoint_insert_right]
theorem oz : Disjoint A1 (insert v A2) := by simp [S.v1, S.d12, disjoint_insert_right]
theorem w1 : Disjoint A1 (insert v (insert u A0)) := by
  simp [S.v1, S.u1, S.d01.symm, disjoint_insert_right]
theorem w2 : Disjoint A2 (insert v (insert u A0)) := by
  simp [S.v2, S.u2, S.d02.symm, disjoint_insert_right]
end Slots

section
variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R : Finset α} (hR : R.card = r)
  {f f' : Finset α → ℝ} {F : Equiv.Perm α → ℝ} {D D' : Dir α} {κ : ℕ → ℝ}
include hN hr hR

/-- Inner product of a pair with a function of its first row. -/
theorem pair_coef {A B : Finset α} (dis : Disjoint A B) {z : ℕ → Finset α → ℝ} (hz : ∀ d, Harm d (z d))
    (x : Exp r (fun _ => D 0) z fun π => f (pl A π) * out B.card f' (pl A π))
    (g : Gr r R (fun _ => D 0) (fun _ => D 0) κ) (m : Mean0 r fun _ => D 0)
    (loc : ∀ c, ∃ φ : Finset α → ℝ, ∀ π, D 0 c π = φ (pl A π)) (h0 : 1 ≤ d) (hd : d ≤ r)
    {a : Finset α → ℝ} (ha : Harm d a) :
    E (fun π => f (pl A π) * f' (pl B π) * D 0 a π) = κ d * J (z d) a R R := by
  obtain ⟨φ, hφ⟩ := loc a
  rw [← x.coef hN hr hR hz g m h0 hd ha]
  rw [E_congr (Y := fun π => (f (pl A π) * φ (pl A π)) * f' (pl B π)) fun π => by rw [hφ]; ring,
    E_out (fun S => f S * φ S) f' dis]
  exact E_congr fun π => by rw [hφ]; ring

/-- The disjoint support identity for a triple. -/
theorem triple {A B C : Finset α} (dB : Disjoint A B) (dC : Disjoint A C)
    (sq : ∀ X, f X * f X = f X) {f'' : Finset α → ℝ} {z z' y : ℕ → Finset α → ℝ}
    (hz : ∀ d, Harm d (z d)) (hz' : ∀ d, Harm d (z' d)) (hy : ∀ d, Harm d (y d)) {D D' : Dir α}
    {κ κ' : ℕ → ℝ} (x : Exp r D z fun π => f (pl A π) * out B.card f' (pl A π))
    (x' : Exp r D z' fun π => f (pl A π) * out C.card f'' (pl A π))
    (x'' : Exp r D' y fun π => f'' (pl C π)) (g : Gr r R D D κ) (m : Mean0 r D)
    (g' : Gr r R D D' κ') (m' : Mean0 r D') :
    E (fun π => f (pl A π) * f' (pl B π)) * E (fun π => f'' (pl C π)) -
      E (fun π => f (pl A π) * f' (pl B π)) * E (fun π => f (pl A π) * f'' (pl C π)) =
      - ∑ d ∈ Icc 1 r, (κ' d * J (z d) (y d) R R - κ d * J (z d) (z' d) R R) := by
  have a := x.mul hN hr hR x'' hz hy g' m'
  have b := x.mul hN hr hR x' hz hz' g m
  rw [E_out f f' dB, E_out f f'' dC]
  have e : E (fun π => f (pl A π) * out B.card f' (pl A π) * f'' (pl C π)) =
      E (fun π => f (pl A π) * out B.card f' (pl A π) * (f (pl A π) * out C.card f'' (pl A π))) := by
    rw [E_out (fun X => f X * out B.card f' X) f'' dC]
    exact E_congr fun π => by linear_combination -(out B.card f' (pl A π) * out C.card f'' (pl A π)) * sq (pl A π)
  rw [sum_sub_distrib]
  linarith
end
#print axioms triple
#print axioms pair_coef
end Erdos1020.Tri
