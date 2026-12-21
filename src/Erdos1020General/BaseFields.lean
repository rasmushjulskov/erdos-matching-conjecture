import Erdos1020General.BaseForms

/-! Recover the disjoint and squared disjoint forms from the two
observable fields. The symmetry identity removes a duplicate moment. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n}

theorem mean_D (hn : 2*r ≤ n) (f : Row n → ℝ) : mean r (D r f) = 0 := by
  have h : mean r (K r univ f) = mean r f :=
    avg_disj_marginal _ _ _ (by rw [card_univ,Fintype.card_fin]; omega) _
  have g : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)
  change avg (space r (Fin n)) (fun X => D r f X) = 0
  unfold mean at h
  simp only [D,mean,div_eq_mul_inv,avg_mul_right,avg_sub,avg_const g,h,sub_self,zero_mul]

theorem Frame.room_all (p : Frame m r M T) : 2*r ≤ n :=
  p.room.trans (by simpa using card_le_univ T)

theorem Frame.mean_U (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    mean r (slack m r G H) = avgSlack m r G H := by
  have hr := p.hr
  have hm := p.hm
  have e := mean_D p.room_all (upperTest m r G H)
  have he : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by
    rw [card_univ,Fintype.card_fin]; exact p.within.le)
  change avg (space r (Fin n)) (fun X => D r (upperTest m r G H) X) = 0 at e
  simp_rw [D_test p.hm (show 2 ≤ r by omega),avg_mul_left,avg_sub,avg_const he] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (low_pos (by omega) (by omega)).ne')

theorem Frame.mean_J (p : Frame m r M T) (H : Row n → ℝ) :
    mean r (secondField r H) = 0 := by
  rw [second_eq p.within.le,mean_D p.room_all]

theorem Frame.field_upper (p : Frame m r M T) (G : Family n) (H f : Row n → ℝ) :
    ip r (D r (ind G)) f =
      (lowWeight (m+1) r * (ip r (slack m r G H) f - avgSlack m r G H * mean r f) -
        lowWeight m r * ip r (secondField r H) f)/upWeight m r := by
  have hr := p.hr
  rw [eq_div_iff (up_pos p.hm (by omega : 2 ≤ r)).ne']
  unfold ip dot mean
  simp only [← avg_mul_left,← avg_mul_right,← avg_sub]
  refine avg_congr fun X _ => ?_
  rw [D_upper p.hm (by omega) p.within.le G H,mul_right_comm,
    div_mul_cancel₀ _ (up_pos p.hm (by omega : 2 ≤ r)).ne']
  ring

theorem Frame.field_gain (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let V := nested (r-1) H
    ip r (secondField r H) (ind G) =
      (lowWeight (m+1) r * (ip r (slack m r G H) V - avgSlack m r G H * mean (r-1) H) -
        lowWeight m r * ip r (secondField r H) V)/upWeight m r := by
  have hr := p.hr
  dsimp only
  rw [second_eq p.within.le,D_symmetric (by omega) p.within (nested (r-1) H),
    p.field_upper G H,lower_identity p.within.le,second_eq p.within.le]

theorem Frame.field_mixed (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let J := secondField r H
    ip r (D r (ind G)) J =
      (lowWeight (m+1) r * ip r (slack m r G H) J -
        lowWeight m r * ip r J J)/upWeight m r := by
  dsimp only
  rw [p.field_upper G H,p.mean_J,mul_zero,sub_zero]

theorem Frame.field_centered (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let U := slack m r G H
    let V := D r (upperTest m r G H)
    ip r V V = lowWeight (m+1) r ^ 2 * (ip r U U - avgSlack m r G H ^ 2) := by
  have hr := p.hr
  have h := centered_square p.within.le (slack m r G H)
  rw [cov,p.mean_U,← sq] at h
  dsimp only
  rw [← h,ip,dot,← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [D_test p.hm (by omega)]
  ring

theorem Frame.field_square (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let U := slack m r G H
    let V := D r (ind G)
    let J := secondField r H
    let a := upWeight m r
    let b := lowWeight m r
    ip r V V =
      (lowWeight (m+1) r ^ 2 * (ip r U U - avgSlack m r G H ^ 2) -
        2*a*b*ip r V J - b^2 * ip r J J)/a^2 := by
  have hr := p.hr
  dsimp only
  rw [eq_div_iff (pow_ne_zero _ (up_pos p.hm (by omega : 2 ≤ r)).ne'),← p.field_centered G H,
    second_eq p.within.le]
  unfold upperTest blend ip dot
  simp only [D_add,← avg_mul_left,← avg_mul_right,← avg_sub]
  refine avg_congr fun X _ => ?_
  ring

#print axioms Frame.mean_U
#print axioms Frame.mean_J
#print axioms Frame.field_gain
#print axioms Frame.field_mixed
#print axioms Frame.field_square
end Erdos1020.Slice.Traces
