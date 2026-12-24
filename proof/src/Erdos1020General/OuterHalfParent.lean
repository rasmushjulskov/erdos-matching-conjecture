import Erdos1020General.OuterHalfStep

/-! Average the negative-part inequality on all extensions of a fixed parent. A positive fractional lower weight forces every one of these extensions to succeed. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {a : Fin n → ℝ} {Y : Row n} {v s : ℝ} {Z B : Row n → ℝ}

def Supports (r : ℕ) (a : Fin n → ℝ) (s : ℝ) (Z B : Row n → ℝ) : Prop :=
  ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, B Y < 1 → 0 ≤ lin a X+s+Z X

def debit (a : Fin n → ℝ) (s : ℝ) (Z : Row n → ℝ) (X Y : Row n) :=
  (-1)*(increment (lin a) X Y * disturbed a s Z X)-1/2*(increment (lin a) X Y*increment Z X Y)

def squareInc (f : Row n → ℝ) (X Y : Row n) := increment f X Y ^ 2

theorem on_extension (hr : 2 ≤ r) (hy : Y ∈ space (r-1) (Fin n))
    {I : Row n} (hi : I ∈ layer 1 Yᶜ) : Y ∪ I ∈ space r (Fin n) ∧ Y ∈ layer (r-1) (Y ∪ I) := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hi
  have t := (mem_powersetCard.mp hy).2
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_powersetCard.mpr ⟨subset_union_left,t⟩⟩
  rw [card_union_of_disjoint (subset_compl_iff_disjoint_left.mp sub),sz,t]
  omega

theorem parent_debit (hr : 2 ≤ r) (hn : r < n) (hy : Y ∈ space (r-1) (Fin n))
    (p : 0 < v) (b : Probability (r-1) B) (ok : Supports r a s Z B) :
    extend Y (fun X => debit a s Z X Y) ≤
      B Y*extend Y (fun X => squareInc (lin a) X Y)+
      v/4*extend Y (fun X => squareInc (lin a) X Y)+
      (1/(4*v)+1/4)*extend Y (fun X => squareInc Z X Y) := by
  let c := -(B Y * negPart (extend Y (lin a)+s+extend Y Z))
  rw [← zero_add (B Y*_),← mul_zero c,← jump_zero hn hy (lin a)]
  unfold extend
  rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add,← avg_add]
  refine avg_mono fun I hi => ?_
  obtain ⟨ex,inc⟩ := on_extension hr hy hi
  let X := Y ∪ I
  have l := half_scalar p (b _ hy).1 (b _ hy).2 (lin a X+s+Z X)
    (increment (lin a) X Y) (increment Z X Y) (ok X ex _ inc)
  rw [show lin a X+s+Z X-increment (lin a) X Y-increment Z X Y =
      extend Y (lin a)+s+extend Y Z by rw [increment,increment]; ring] at l
  simp only [debit,disturbed,squareInc,neg_one_mul]
  exact l

theorem parent_charge (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hy : Y ∈ space (r-1) (Fin n)) (p : 0 < v) (b : Probability (r-1) B)
    (ok : Supports r a s Z B) :
    cutScale n r*extend Y (fun X => debit a s Z X Y) ≤
      inflation n r*variance r a*B Y+
      v/4*(cutScale n r*extend Y (fun X => squareInc (lin a) X Y))+
      (1/(4*v)+1/4)*(cutScale n r*extend Y (fun X => squareInc Z X Y)) := by
  have e := mul_le_mul_of_nonneg_left (parent_debit hr hn hy p b ok)
    (scale_pos (by omega) hn.le).le
  have j := mul_le_mul_of_nonneg_right (jump_sq hr hn ha hy) (b _ hy).1
  unfold squareInc at e ⊢
  linarith only [e,j]

#print axioms on_extension
#print axioms parent_debit
#print axioms parent_charge
end Erdos1020.Slice.Traces.Outer
