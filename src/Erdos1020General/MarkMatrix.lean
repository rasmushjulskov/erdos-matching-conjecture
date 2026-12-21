import Erdos1020General.MarkResponse

/-! The truncated mean in the selector matrix. Use the same slope
as the four-row system when m = 2, by weakening both sides. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
open TwoLayer
variable {n m t : ℕ} {M T : Row n} {i : Fin n} {G : Family n} {H : Row n → ℝ}
  {l p a b c r u v w x y j : ℝ}

def refusalMatrix (j w c a : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![j,w,c],![w,1,0],![c,0,a]]

theorem refusal_psd (a0 : 0 < a) (h : c^2 ≤ a*(j-w^2)) :
    Positive (refusalMatrix j w c a) := by
  intro b
  apply le_of_mul_le_mul_left _ a0
  simp [form,refusalMatrix,Fin.sum_univ_succ]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (b 0)),
    sq_nonneg (a*b 2+c*b 0),mul_nonneg a0.le (sq_nonneg (w*b 0+b 1))]

def slope (m : ℕ) := 1+xParam m/2
def amplitude (m : ℕ) := if m ≤ 3 then 1 else (3:ℝ)/4
def markCost (m : ℕ) (l : ℝ) := (xParam m*amplitude m)^2*((1-l)/l)

theorem swing_weaken (hm : 2 ≤ m) (l0 : 0 < l) (l1 : l < 1) (le : l ≤ p)
    (s : Swing m b p x y) (x0 : 0 ≤ x) (vv : x^2 ≤ y) (up : slope m*x ≤ b) :
    (b-slope m*x)^2 ≤ markCost m l*(y-x^2) := by
  have g : 0 < (m:ℝ) := by positivity
  have h : drift m ≤ m*slope m := by
    rw [drift,slope,xParam]
    have e : damp m ≤ 1/2 := by unfold damp; split <;> norm_num
    field_simp
    linarith only [e]
  have z : (m:ℝ)*(b-slope m*x) ≤ m*b-drift m*x := by
    linarith only [mul_le_mul_of_nonneg_right h x0]
  have a := mul_nonneg g.le (sub_nonneg.mpr up)
  have f := s l l1 le (sub_nonneg.mp (a.trans z))
  have cost : allowance m^2 ≤ amplitude m^2 := by
    rcases (show m=2 ∨ m=3 ∨ 4 ≤ m by omega) with e|e|e
    · norm_num [allowance,amplitude,e]
    · norm_num [allowance,amplitude,e]
    simp [allowance,amplitude,show ¬m≤3 by omega,show m≠2 by omega,show m≠3 by omega]
  have t := (mul_le_mul le (pow_le_pow_left₀ a z 2) (sq_nonneg _) (l0.le.trans le)).trans f
  have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr l1.le))
    (sub_nonneg.mpr vv)
  apply le_of_mul_le_mul_left _ (show 0 < l*(m:ℝ)^2 by positivity)
  rw [mul_assoc l,← mul_pow]
  exact (t.trans d).trans_eq (by unfold markCost xParam; field_simp)

theorem swing_matrix (hm : 2 ≤ m) (l0 : 0 < l) (l1 : l < 1) (le : l ≤ p)
    (s : Swing m b p x y) (b0 : 0 ≤ b) (x0 : 0 ≤ x) (vv : x^2 ≤ y)
    (first : x ≤ u) (second : y ≤ v) :
    ∃ z, 0 ≤ z ∧ z ≤ u ∧ slope m*z ≤ b ∧
      Positive (refusalMatrix v z (b-slope m*z) (markCost m l)) := by
  have a : 0 < amplitude m := by unfold amplitude; split <;> norm_num
  have cost : 0 < markCost m l :=
    mul_pos (pow_pos (mul_pos (x_pos hm) a) _) (div_pos (sub_pos.mpr l1) l0)
  have h : 0 < slope m := by unfold slope; have := x_pos hm; positivity
  rcases le_total (slope m*x) b with lo|hi
  · refine ⟨x,x0,first,lo,refusal_psd cost ?_⟩
    exact (swing_weaken hm l0 l1 le s x0 vv lo).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub second le_rfl) cost.le)
  have z : b/slope m ≤ x := (div_le_iff₀ h).mpr (by rwa [mul_comm])
  have z0 := div_nonneg b0 h.le
  have e := mul_div_cancel₀ b h.ne'
  refine ⟨b/slope m,z0,z.trans first,e.le,refusal_psd cost ?_⟩
  rw [e,sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg cost.le (sub_nonneg.mpr ((pow_le_pow_left₀ z0 z 2).trans (vv.trans second)))

theorem Frame.selector_matrix (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (ls : LSStatement m t) (hit : ∃ X ∈ G, X ⊆ T) (last : Last M i)
    (l0 : 0 < l) (l1 : l < 1) (le : l ≤ density m t T G H) :
    ∃ z, 0 ≤ z ∧ z ≤ refusalCap m t 1 M T i G H ∧ slope m*z ≤ lowWeight m t ∧
      Positive (refusalMatrix (refusalCap m t 2 M T i G H) z
        (lowWeight m t-slope m*z) (markCost m l)) := by
  have h := p.hr
  have v := p.moment_bounds G H
  exact swing_matrix p.hm l0 l1 le (p.swing o ls hit) (low_pos p.hm (by omega)).le v.1 v.2
    (p.secants o last (.inl rfl)) (p.secants o last (.inr rfl))

#print axioms refusal_psd
#print axioms swing_matrix
#print axioms Frame.selector_matrix
end Erdos1020.Slice.Traces
