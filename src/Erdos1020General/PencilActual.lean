import Erdos1020General.PencilRotate

/-! Reconstruct the three local weights and both disjoint fields on actual rows. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

variable (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)

include p

theorem positive_b : 0 < (actual m r G H).b := by
  have hm := p.hm
  have hr := p.hr
  exact low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)

theorem restore_T (X : Row n) :
    (actual m r G H).b * (observe m r G H X).z = upperTest m r G H X :=
  mul_div_cancel₀ _ (positive_b p G H).ne'

theorem restore_W (X : Row n) :
    (observe m r G H X).W (actual m r G H) = nested (r-1) H X := by
  rw [Obs.W,restore_T p]
  simp only [observe,actual,Point.A,gapField,upperTest,blend,upWeight]
  ring

theorem restore_D (X : Row n) :
    (observe m r G H X).D0 (actual m r G H) = 1-ind G X := by
  rw [Obs.D0,restore_T p]
  simp only [observe,actual,gapField,upperTest,blend,upWeight]
  ring

theorem restore_x (X : Row n) :
    (actual m r G H).b * (observe m r G H X).x = D r (upperTest m r G H) X := by
  have b : 0 < lowWeight (m+1) r := positive_b p G H
  have e : scaled m r G H =
      fun Y => (lowWeight (m+1) r)⁻¹ * upperTest m r G H Y + 0*ind G Y := by
    funext Y
    unfold scaled
    ring
  change lowWeight (m+1) r * D r (scaled m r G H) X = _
  rw [e,D_add,zero_mul,add_zero,mul_inv_cancel_left₀ b.ne']

theorem restore_U (X : Row n) :
    (observe m r G H X).U (actual m r G H) = slack m r G H X := by
  have hr := p.hr
  apply mul_left_cancel₀ (positive_b p G H).ne'
  rw [Obs.U,mul_add,restore_x p,D_test p.hm (by omega)]
  simp only [actual]
  ring

theorem restore_J (X : Row n) :
    (observe m r G H X).J (actual m r G H) = secondField r H X := by
  have e : gapField r G H = fun Y => 1*ind G Y + (-1)*nested (r-1) H Y := by
    ext Y; unfold gapField; ring
  rw [Obs.J,restore_x p,second_eq p.within.le]
  unfold upperTest blend
  simp only [observe,actual,Point.A,e,upWeight,D_add]
  ring

theorem allowed (o : Pair (m+1) r G H) (ls : LSStatement m r) (X : Row n)
    (hx : X ∈ space r (Fin n)) :
    (observe m r G H X).Allowed (actual m r G H) := by
  have hr := p.hr
  have v := o.lift (by omega : 1 ≤ r) hx
  have g : 0 ≤ (observe m r G H X).v := sub_nonneg.mpr v.2
  refine ⟨by rw [restore_W p]; exact v.1,
    by rw [restore_D p]; exact sub_nonneg.mpr (ind_range G X).2,g,?_ ,?_⟩
  · rw [restore_U p]
    by_cases h : X ∈ G
    · exact mul_nonneg g (o.localizes p.hm (by omega) p.ground ls X h).1
    have e : nested (r-1) H X = 0 := le_antisymm (by simpa [ind,h] using v.2) v.1
    simp [observe,gapField,ind,h,e]
  · rw [restore_J p]
    by_cases h : X ∈ G
    · apply mul_nonneg g
      have l := (o.localizes p.hm (by omega) p.ground ls X h).2.1
      simp only [Point.theta,actual,secondField,mul_div_cancel₀ _
        (rate_pos (show 2 ≤ r by omega) p.within).ne']
      linarith only [l]
    have e : nested (r-1) H X = 0 := le_antisymm (by simpa [ind,h] using v.2) v.1
    simp [observe,gapField,ind,h,e]

#print axioms restore_W
#print axioms restore_D
#print axioms restore_U
#print axioms restore_J
#print axioms allowed
end Erdos1020.Slice.Traces.Pencil
