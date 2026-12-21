import Erdos1020General.FirstStrips

/-! Scalar estimates in the corner m,r ≥ 24. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {e : ℝ}

def inflation (n r : ℕ) := ((n:ℝ)-1)/(n-r)

theorem inv24 (hk : 24 ≤ k) : 1/(k:ℝ) ≤ 1/24 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)

theorem corner_weights (hk : 24 ≤ k) (hr : 24 ≤ r) :
    351/1000 ≤ lowWeight (k+1) r ∧ lowWeight (k+1) r ≤ lowWeight k r ∧
    lowWeight k r ≤ 377/1000 := by
  have t : 2 ≤ r := by omega
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have u := Weights.delta (by omega : 2 ≤ k) t
  refine ⟨le_trans ?_ (Weights.tail (by omega) t),?_,?_⟩
  · linarith only [inv24 hr]
  · linarith only [u,show 0 ≤ 1/(6*(k:ℝ)*(k+1)) by positivity]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine (Weights.affine (by omega) t).trans ?_
  have jp : (23:ℝ) ≤ j := by exact_mod_cast (show 23 ≤ j by omega)
  unfold Weights.linear
  field_simp
  linarith only [jp]

theorem corner_inflation (hk : 24 ≤ k) (hr : 24 ≤ r) (pop : n = (k+1)*r-1) :
    inflation n r ≤ 521/500 := by
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have pos : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
  have f : (n:ℝ) = ((k:ℝ)+1)*r - 1 := by
    rw [pop,Nat.cast_sub (show 1 ≤ (k+1)*r by omega),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [inflation,div_le_iff₀ pos]
  linarith only [f,rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]

theorem corner_loss (hk : 24 ≤ k) (hr : 24 ≤ r) (eu : e ≤ 1) :
    199/2000 * xParam k ≤ loss k r e := by
  have a : 623/1000 ≤ upWeight k r := by
    rw [upWeight]
    linarith only [(corner_weights hk hr).2.2]
  refine le_trans ?_ (loss_base (by omega) (by omega) eu (by norm_num) a (by positivity)
    (Weights.delta (by omega) (by omega)))
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  unfold xParam
  field_simp
  linarith only [rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]

theorem corner_mix (hk : 24 ≤ k) (hr : 24 ≤ r) (ep : 0 ≤ e) (eu : e ≤ 1) :
    (623/1000)^2*e*(1-e) ≤ mixBound k r e := by
  refine mix_base (by omega) (by omega) ep eu (by norm_num) ?_
  rw [upWeight]
  linarith only [(corner_weights hk hr).2.2]

theorem Obstruction.small_rates (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    xParam k ≤ 2*energy k r G H ∧ excess r G H ≤ 2/5*energy k r G H ∧
    excess r G H ≤ 1/40 ∧ 607/1000 ≤ mean (r-1) H := by
  have s : 3 ≤ k := by omega
  have t : 3 ≤ r := by omega
  have lt := (p.nontrivial (by omega) (by omega)).1
  have ep : 0 ≤ excess r G H := (by positivity : 0 ≤ 1/(r:ℝ)*(1/4)).trans
    (p.min_rate (by omega) (by omega) pop)
  have v := p.energy_pos s t pop ls
  have xp := (x_pos (by omega : 2 ≤ k)).le
  obtain ⟨bl,bb,bu⟩ := corner_weights hk hr
  have b2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ lowWeight (k+1) r) (bb.trans bu) 2) v.le
  have e : excess r G H ≤ 81/1000 := by
    linarith only [(p.coarse s t pop ls).trans b2,xp,small]
  have mm := add_le_add (corner_mix hk hr ep lt.le)
    (mul_le_mul_of_nonneg_right (corner_loss hk hr lt.le) (sub_nonneg.mpr lt.le))
  have g := mm.trans (p.energy_test s t pop ls)
  have x := mul_le_mul_of_nonneg_left (inv24 hk) xp
  change xParam k * xParam k ≤ _ at x
  have a : (199/2000*(919/1000)-1/96)*xParam k + (623/1000)^2*(919/1000)*excess r G H ≤
      (377/1000)^2 * energy k r G H := by
    linarith only [g,x,b2,mul_le_mul_of_nonneg_left e xp,mul_le_mul_of_nonneg_left e ep]
  have z : excess r G H ≤ 2/5*energy k r G H := by linarith only [a,xp,v]
  have j : excess r G H ≤ 1/40 := by linarith only [z,small]
  refine ⟨by linarith only [a,ep,v],z,j,?_⟩
  rw [p.densities.2,upWeight]
  linarith only [mul_le_mul (by linarith : 623/1000 ≤ 1-lowWeight (k+1) r)
    (by linarith : 39/40 ≤ 1-excess r G H) (by norm_num) (by linarith)]

#print axioms corner_loss
#print axioms Obstruction.small_rates
end Erdos1020.Slice
