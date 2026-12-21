import Erdos1020General.CliqueGap

/-! The mixed inequality already bounds the linear energy away from
zero when either parameter is small. Here k counts the marked labels. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {e : ℝ}

def loss (k r : ℕ) (e : ℝ) :=
  let d := lowWeight k r - lowWeight (k+1) r
  ((k:ℝ)-1/(r:ℝ))*(upWeight k r+d*(1-e))*d

theorem loss_base (hk : 3 ≤ k) (hr : 3 ≤ r) (eu : e ≤ 1) {a d : ℝ}
    (l : 0 ≤ a) (a0 : a ≤ upWeight k r) (pos : 0 ≤ d)
    (dl : d ≤ lowWeight k r - lowWeight (k+1) r) :
    ((k:ℝ)-1/(r:ℝ))*a*d ≤ loss k r e := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have f : 0 ≤ (k:ℝ)-1/(r:ℝ) := by linarith only [y,show (3:ℝ) ≤ k by exact_mod_cast hk]
  have z := a0.trans (le_add_of_nonneg_right (mul_nonneg (pos.trans dl) (sub_nonneg.mpr eu)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left z f) dl pos (mul_nonneg f (l.trans z))

theorem mix_base (hk : 3 ≤ k) (hr : 3 ≤ r) (ep : 0 ≤ e) (el : e ≤ 1) {a : ℝ}
    (ap : 0 ≤ a) (la : a ≤ upWeight k r) :
    a^2 * e * (1-e) ≤ mixBound k r e := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have s : 1 ≤ (1-xParam k*(1/(r:ℝ)))*(1+xParam k) := by
    have q := mul_le_mul y (add_le_add_right (x_half (by omega : 2 ≤ k)) 1)
      (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left q xp,xp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ ap la 2).trans (le_mul_of_one_le_left (sq_nonneg _) s)) ep) (sub_nonneg.mpr el)

theorem first_general (hk : 4 ≤ k) (hr : 3 ≤ r) (ep : 0 ≤ e) (eu : e < 151/250) :
    (3/400)*xParam k + (11/100)*e + xParam k ^ 2/4 ≤
      mixBound k r e + loss k r e * (1-e) := by
  have kp : (4:ℝ) ≤ k := by exact_mod_cast hk
  have u : e ≤ 1 := by linarith
  have a : 37/64 ≤ upWeight k r := by
    rw [upWeight]
    linarith only [Weights.upper hk (by omega : 2 ≤ r)]
  have l : 7/100*xParam k ≤ loss k r e := by
    refine le_trans ?_ (loss_base (by omega) hr u (by norm_num) a (by positivity)
      (Weights.delta (by omega) (by omega)))
    unfold xParam
    field_simp
    have rp : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]
  have m : 13/100*e ≤ mixBound k r e := by
    refine le_trans ?_ (mix_base (by omega) hr ep u (by norm_num) a)
    linarith only [mul_le_mul_of_nonneg_left eu.le ep,ep]
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have h : xParam k ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) kp
  linarith only [m,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr u),ep,
    mul_le_mul_of_nonneg_left h xp,mul_le_mul_of_nonneg_left h ep]

theorem first_four (hr : 3 ≤ r) (ep : 0 ≤ e) (eu : e < 151/250) :
    (3/400)*xParam 3 + (11/100)*e + xParam 3 ^ 2/4 ≤
      mixBound 3 r e + loss 3 r e * (1-e) := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  obtain ⟨_,cap,_,d⟩ := Weights.four_bounds hr
  have a : 5/9 ≤ upWeight 3 r := by rw [upWeight]; linarith
  have u : e ≤ 1 := by linarith
  have l : 31/1000 ≤ loss 3 r e := by
    refine le_trans ?_ (loss_base (by decide) hr u (by norm_num) a (by norm_num) d)
    push_cast
    linarith
  have m : 144/1000*e ≤ mixBound 3 r e := by
    have s : 32/27 ≤ (1-xParam 3*(1/(r:ℝ)))*(1+xParam 3) := by
      unfold xParam
      push_cast
      linarith
    have p := mul_le_mul s (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/9) a 2)
      (sq_nonneg _) (by linarith only [s])
    unfold mixBound
    linarith only [ep,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p ep)
      (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left eu.le ep]
  have q : xParam 3 = 1/3 := by norm_num [xParam]
  rw [q]
  linarith only [ep,m,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr u)]

theorem Obstruction.coarse (p : Obstruction (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    (3/400)*xParam k + (11/100)*excess r G H ≤ lowWeight (k+1) r ^ 2 * energy k r G H := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have ep := (p.gap_prob (by omega)).mean_range.1
  rw [gap_mean hn.le] at ep
  have eu := (p.clique_gap hk hr pop ls).2
  have t := p.energy_test hk hr pop ls
  apply le_of_add_le_add_right (a := xParam k ^ 2/4)
  refine le_trans ?_ t
  rcases hk.eq_or_lt with rfl | v
  · exact first_four hr ep eu
  exact first_general v hr ep eu

#print axioms first_four
#print axioms first_general
#print axioms Obstruction.coarse
end Erdos1020.Slice
