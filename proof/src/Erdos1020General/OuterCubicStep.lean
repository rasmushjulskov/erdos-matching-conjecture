import Erdos1020General.OuterHalfStep

/-! Linearize the missing square in the positive-part cubic with a free scalar shared by all parents and marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {α : Type*} {D : Finset α} {c y : α → ℝ} {a K : ℝ}

theorem pos_lip (a c : ℝ) :
    (posPart (a+c)-posPart a)^2 ≤ c*(posPart (a+c)-posPart a) ∧
    c*(posPart (a+c)-posPart a) ≤ c^2 := by
  unfold posPart
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 (a+c) with hb|hb <;>
    simp only [max_eq_left,max_eq_right,ha,hb] <;> constructor <;> nlinarith

theorem pos_contract (ne : D.Nonempty) (z : avg D c = 0)
    (hy : ∀ i ∈ D, y i = posPart (a+c i)) :
    avg D (fun i => y i^2) - (avg D y)^2 ≤ avg D (fun i => c i*y i) ∧
      avg D (fun i => c i*y i) ≤ avg D (fun i => c i^2) := by
  have t : ∀ i ∈ D, (y i-posPart a)^2 ≤ c i*(y i-posPart a) ∧
      c i*(y i-posPart a) ≤ c i^2 := fun i hi => by rw [hy i hi]; exact pos_lip _ _
  have l := avg_mono (A := D) fun i hi => (t i hi).1
  have u := avg_mono (A := D) fun i hi => (t i hi).2
  simp only [sub_sq,mul_sub,avg_sub,avg_add,avg_mul_left,avg_mul_right,avg_const ne,
    z,zero_mul,sub_zero] at l u
  exact ⟨by linarith only [l,sq_nonneg (avg D y-posPart a)],u⟩

theorem positive_square (ne : D.Nonempty) (z : avg D c = 0) (cap : ∀ i ∈ D, c i ≤ K)
    (y : α → ℝ) (p : ℝ) :
    avg D (fun i => c i*y i^2) ≤ 2*(avg D y-p)*avg D (fun i => c i*y i) +
      K*(avg D (fun i => y i^2)-(avg D y)^2)+K*p^2 := by
  have t : (avg D fun i => c i*(y i-(avg D y-p))^2) ≤
      avg D (fun i => K*(y i-(avg D y-p))^2) :=
    avg_mono fun i hi => mul_le_mul_of_nonneg_right (cap i hi) (sq_nonneg _)
  have e (i) (v : ℝ) : c i*(y i-v)^2 = c i*y i^2-2*v*(c i*y i)+c i*v^2 := by ring
  simp only [e] at t
  simp only [avg_mul_left,sub_sq,avg_sub,avg_add,avg_mul_right,avg_const ne,z,zero_mul,add_zero] at t
  linarith only [t]

theorem cubic_one (ne : D.Nonempty) (z : avg D c = 0) (u : 0 ≤ K) (cap : ∀ i ∈ D, c i ≤ K)
    (hy : ∀ i ∈ D, y i = posPart (a+c i)) (p : ℝ) :
    avg D (fun i => c i*y i^2) ≤ 2*avg D (fun i => c i^2)*avg D y +
      (K-2*p)*avg D (fun i => c i*y i)+K*p^2 := by
  have t : 0 ≤ avg D y := div_nonneg
    (sum_nonneg fun i hi => by rw [hy i hi]; exact le_max_right _ _) (by positivity)
  have g := pos_contract ne z hy
  linarith only [positive_square ne z cap y p,mul_le_mul_of_nonneg_left g.1 u,
    mul_le_mul_of_nonneg_right g.2 t]

#print axioms pos_lip
#print axioms pos_contract
#print axioms positive_square
#print axioms cubic_one
end Erdos1020.Slice.Traces.Outer
