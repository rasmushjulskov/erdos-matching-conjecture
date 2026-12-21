import Erdos1020General.TailSpectral

/-! Quadratic bounds for J and the higher part of U in the corner.
We will use them only after assuming that the linear energy is small. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem Pair.small_higher (p : Pair (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (higherSlack k r G H) (higherSlack k r G H) ≤ 203/100 * xParam k ^ 2 := by
  have a := (corner_weights hk hr).1
  have b := p.higher_bound (by omega) (by omega) pop
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 351/1000) a 2
  have d : 0 ≤ ip r (higherSlack k r G H) (higherSlack k r G H) := EMC.Spec.nonneg _ _
  linarith only [b,d,mul_le_mul_of_nonneg_right c d,sq_nonneg (xParam k)]

theorem Obstruction.small_second (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    ip r (secondField r H) (secondField r H) ≤ (1011/1000)^2*energy k r G H := by
  have v := p.energy_pos (by omega) (by omega) pop ls
  have a := (p.small_rates hk hr pop ls small).1
  have b := p.second_bound (by omega) (by omega) pop
  have t : xParam k ≤ 1/24 := inv24 hk
  linarith only [b,v,mul_le_mul t a (x_pos (by omega)).le (by norm_num)]

theorem Pair.weighted_norm (p : Pair (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (hn : r < n) :
    let T := upperTest k r G H
    let L := lin (label k r G H)
    let f := fun X => (upWeight k r - T X) * L X
    ip r f f ≤ (649/1000)^2 * energy k r G H := by
  obtain ⟨bl,bb,bu⟩ := corner_weights hk hr
  have a : 351/1000 ≤ lowWeight k r := bl.trans bb
  rw [energy,variance_eq (by omega) hn (label_zero _ _ _ _)]
  dsimp only [ip,dot,mean]
  rw [← avg_mul_left]
  refine avg_mono fun X hx => ?_
  have h := p.blend_prob (by omega) k (by omega) X hx
  have s : (upWeight k r - upperTest k r G H X)^2 ≤ (649/1000)^2 := by
    unfold upWeight
    exact sq_le_sq' (by linarith only [bu,h.2]) (by linarith only [a,h.1])
  rw [← sq,mul_pow]
  exact mul_le_mul_of_nonneg_right s (sq_nonneg _)

theorem mixed_young {v : ℝ} {f g : Row n → ℝ}
    (a : ip r f f ≤ (1011/1000)^2*v) (b : ip r g g ≤ (649/1000)^2*v) :
    -(1011/1000)*(649/1000)*v ≤ ip r f g := by
  have z := EMC.Spec.nonneg (space r (Fin n)) (fun X => 649*f X + 1011*g X)
  have e : ip r (fun X => 649*f X + 1011*g X) (fun X => 649*f X + 1011*g X) =
      649^2 * ip r f f + 2*649*1011 * ip r f g + 1011^2 * ip r g g := by
    simp only [ip,dot,← avg_mul_left,← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  change 0 ≤ ip _ _ _ at z
  linarith only [e,a,b,z]

theorem Obstruction.mixed_loss (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    -(117/1000) ≤ mixed k r G H H (label k r G H) := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have e := mixed_young (p.small_second hk hr pop ls small) (p.weighted_norm hk hr hn)
  rw [mixed,le_div_iff₀ (low_pos (by omega) (by omega))]
  linarith only [small,e,(corner_weights hk hr).1]

theorem Obstruction.boundary_min (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    (1-(1/24)^2)*(607/1000)*energy k r G H-117/1000*xParam k ≤
      moment r H (label k r G H) (slack k r G H) (xParam k) := by
  have h := (p.small_rates hk hr pop ls small).2.2.2
  have v := p.energy_pos (by omega) (by omega) pop ls
  have w : 1-((1:ℝ)/24)^2 ≤ 1-1/(k:ℝ)*(1/(r:ℝ)) := by
    rw [sq]
    exact sub_le_sub_left (mul_le_mul (inv24 hk) (inv24 hr) (by positivity) (by positivity)) 1
  have a := mul_le_mul_of_nonneg_right (mul_le_mul w h (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 1-(1/24)^2).trans w)) v.le
  have b := mul_le_mul_of_nonneg_left (p.mixed_loss hk hr pop ls small) (x_pos (by omega : 2 ≤ k)).le
  refine le_trans ?_ (p.first_lower (by omega) (by omega) pop ls)
  unfold xParam energy at *
  linarith only [a,b]

#print axioms Pair.small_higher
#print axioms Obstruction.boundary_min
end Erdos1020.Slice
