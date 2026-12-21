import Erdos1020General.SizeDirection

/-! Absolute bounds on first-projection and disjoint bilinear forms. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

variable {C V a b : ℝ} {A : ℕ → ℝ} {f g : Row n → ℝ}

theorem ip_size (hf : ip r f f ≤ a^2) (hg : ip r g g ≤ b^2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |ip r f g| ≤ a * b := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [sq_abs,mul_pow]
  exact (Exterior.ip_cauchy _ _ _).trans (mul_le_mul hf hg (nonneg _ _) (sq_nonneg _))

theorem pair_size (p : Frame m r M T) (hf : ip r f f ≤ a^2) (hg : ip r g g ≤ b^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |linearGram r f g| ≤ a*b ∧ |ip r (D r f) g| ≤ a*b := by
  have hr := p.hr
  have e (u : Row n → ℝ) : cov r u u ≤ ip r u u :=
    sub_le_self _ (mul_self_nonneg _)
  have w (u : Row n → ℝ) : ip r (linPart r u) (linPart r u) ≤ ip r u u :=
    (linear_size (by omega) p.within u).2.trans (e u)
  exact ⟨ip_size ((w f).trans hf) ((w g).trans hg) ha hb,
    ip_size ((p.norm_D f).trans ((e f).trans hf)) hg ha hb⟩

theorem joint_pair (p : Frame m r M T) (o : Pair (m+1) r G H)
    (h : Limits r (label m r G H) C V) (q : Table C (5/4*V) A) (i j : Fin 12)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : A (2*degree i) ≤ a^2) (hj : A (2*degree j) ≤ b^2) :
    let F := jointRows m r G H
    |linearGram r (F i) (F j)| ≤ a*b ∧ |ip r (D r (F i)) (F j)| ≤ a*b :=
  pair_size p ((direction_size p o h q i).trans hi) ((direction_size p o h q j).trans hj) ha hb

#print axioms ip_size
#print axioms pair_size
#print axioms joint_pair
end Erdos1020.Slice.Traces.Moments
