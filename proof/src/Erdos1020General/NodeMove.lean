import Erdos1020General.NodePairs

/-! Cancel the moving denominator before bounding each higher difference by its value at zero. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

theorem scale_left {s t : ℝ} (z : ℝ) (h : (z-p.d+p.a)*s ≤ (0-p.d+p.a)*t) :
    (p.theta z+p.d)*s ≤ p.d*t := by
  apply le_of_mul_le_mul_left _ p.tp
  rw [← mul_assoc,← mul_assoc, mul_add,p.td,theta,mul_div_cancel₀ _ p.tp.ne']
  linarith only [h]

theorem left_major (h : 0 ≤ z) :
    p.Major (z-p.d+p.a) (0-p.d+p.a) [z-p.d] [0-p.d] :=
  p.single (p.left le_rfl) (sub_le_sub_right h _)

theorem right_major (h : 0 ≤ z) :
    p.Major (z+p.C+p.a) (0+p.C+p.a) [z+p.C] [0+p.C] :=
  p.single (p.right le_rfl) (add_le_add_left h _)

theorem pair_major (h : 0 ≤ z) :
    p.Major ((z-p.d+p.a)*(z+p.C+p.a)) ((0-p.d+p.a)*(0+p.C+p.a))
      [z+p.C,z-p.d] [0+p.C,0-p.d] := by
  have t := p.twice (p.left le_rfl) (sub_le_sub_right h p.d)
  have e : ∀ x : ℝ, x-p.d+p.B = x+p.C := by intro x; rw [B]; ring
  have a : ∀ x : ℝ, x-p.d+p.base 1 = x+p.C+p.a := by
    intro x; rw [base,Nat.cast_one,B]; ring
  simpa only [scale,e,a] using t

theorem flip_r (n : ℕ) (h : 0 ≤ z) :
    p.R n z = p.dd n [z+p.C,z+p.C,z-p.d] := by
  exact (p.front n [z+p.C,z+p.C] [] (p.left h) (by simp [p.right h])).symm

theorem flip_l (n : ℕ) (h : 0 ≤ z) :
    p.both n z = p.dd n [z+p.C,z-p.d,z-p.d] := by
  exact p.front n [z-p.d,z-p.d] [] (p.right h) (by simp [p.left h])

theorem flip_pair (n : ℕ) (h : 0 ≤ z) :
    p.twicePair n z = p.dd n [z+p.C,z-p.d,z+p.C,z-p.d] := by
  have e : p.twicePair n z = p.dd n [z+p.C,z-p.d,z-p.d,z+p.C] :=
    p.front n [z-p.d,z-p.d] [z+p.C] (p.right h) (by simp [p.left h,p.right h])
  rw [e]
  exact p.exchange n [z+p.C,z-p.d] [] (p.left h) (p.right h) (by simp [p.left h,p.right h])

theorem R_weight (n : ℕ) (h : 0 ≤ z) :
    (p.theta z+p.d)*p.R n z ≤ p.d*p.R n 0 := by
  have u := p.right (le_refl (0:ℝ))
  have g := add_le_add_left h p.C
  apply p.scale_left
  rw [p.flip_r n h,p.flip_r n (le_refl (0:ℝ))]
  exact (((p.left_major h).more u g).more u g).sum n

theorem both_weight (n : ℕ) (h : 0 ≤ z) :
    (p.theta z+p.d)*p.both n z ≤ p.d*p.both n 0 := by
  apply p.scale_left
  rw [p.flip_l n h,p.flip_l n (le_refl (0:ℝ))]
  exact (((p.left_major h).more (p.left le_rfl) (sub_le_sub_right h p.d)).more
    (p.right le_rfl) (add_le_add_left h p.C)).sum n

theorem pair_weight (n : ℕ) (h : 0 ≤ z) :
    (p.theta z+p.d)*p.twicePair n z ≤ p.d*p.twicePair n 0 := by
  have u := p.right (le_refl (0:ℝ))
  have g := add_le_add_left h p.C
  have t := (p.left_major h).more u g
  apply p.scale_left
  rw [p.flip_pair n h,p.flip_pair n (le_refl (0:ℝ))]
  exact ((t.more (p.left le_rfl) (sub_le_sub_right h p.d)).more u g).sum n

end Data

#print axioms Data.pair_major
#print axioms Data.R_weight
#print axioms Data.both_weight
#print axioms Data.pair_weight
end Erdos1020.Slice.Traces.Peak.Nodes
