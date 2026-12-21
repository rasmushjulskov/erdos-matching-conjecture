import Erdos1020General.TailMean

/-! Spectral estimates for the second field J and for the higher
components of U. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def higherSlack (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack k r G H X - avgSlack k r G H - lin (label k r G H) X

theorem lin_blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) :
    linPart r (blend r G H a b) =
      fun X => a * linPart r (ind G) X + b * linPart r (nested (r-1) H) X := by
  ext X
  unfold linPart lin
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold coeff blend
  simp only [add_mul,mul_assoc,avg_add,avg_mul_left]
  ring

theorem gram_blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) :
    let V := nested (r-1) H
    linearGram r (blend r G H a b) (blend r G H a b) =
      a^2 * linearGram r (ind G) (ind G) + 2*a*b*linearGram r (ind G) V + b^2 * linearGram r V V := by
  dsimp only [linearGram,ip]
  rw [lin_blend]
  simp only [dot,← avg_mul_left,← avg_add]
  refine avg_congr fun X _ => ?_
  ring

theorem Pair.lift_energy (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r) (hn : r < n) :
    linearGram r (nested (r-1) H) (nested (r-1) H) ≤ energy k r G H := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have e := scaled_energy a t hn G H
  rw [upperTest,gram_blend] at e
  have c := mul_nonneg (sq_nonneg (upWeight k r)) (linear_size (by omega) hn (ind G)).1
  have d := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (up_nonneg a t)) (low_pos a t).le) (p.cross t hn)
  have f := (linear_size (by omega) hn (nested (r-1) H)).1
  have g : lowWeight (k+1) r ≤ lowWeight k r := sub_nonneg.mp
    (le_trans (by positivity) (Weights.delta a t))
  have b := low_pos (by omega : 2 ≤ k+1) t
  apply le_of_mul_le_mul_left _ (pow_pos b 2)
  linarith only [e,c,d,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.le g 2) f]

theorem Pair.second_bound (p : Pair (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (secondField r H) (secondField r H) ≤ energy k r G H + xParam k ^ 2/4 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have l : Probability r (nested (r-1) H) := fun X _ => avg_range fun Y _ => p.range Y
  rw [second_eq hn.le]
  exact (l.first_bound hk hr pop).2.2.trans (add_le_add_left (p.lift_energy hk hr hn) _)

theorem higher_rep (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) :
    Drest r (upperTest k r G H) = fun X => lowWeight (k+1) r * higherSlack k r G H X := by
  ext X
  have pb := low_pos (by omega : 2 ≤ k+1) hr
  have pr := rate_pos hr hn
  rw [Drest,D,Fintype.card_fin,ratio_one,label_lin hk hr,higherSlack,slack,avgSlack]
  change (_ - _)/rate n r - 0 - _ = _
  field_simp
  ring

theorem Pair.higher_bound (p : Pair (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    lowWeight (k+1) r ^ 2 * ip r (higherSlack k r G H) (higherSlack k r G H) ≤ xParam k^2 / 4 := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := off_size a t pop
  have b := ((p.blend_prob t k a).first_bound hk hr pop).2.2
  rw [add_comm,← sub_le_iff_le_add,← second_pair (by omega : 0 < r)
    (by simpa using hn.2.2 : 2*r ≤ Fintype.card (Fin n)),higher_rep a t hn.2.1,ip,
    scale,comm,scale,← mul_assoc,← sq] at b
  exact b

#print axioms Pair.lift_energy
#print axioms Pair.second_bound
#print axioms Pair.higher_bound
end Erdos1020.Slice
