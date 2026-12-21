import Erdos1020General.OppositeClique

/-! The first projection cannot disappear in the three-row induction.
The small-excess regime uses the new complement correlation estimate. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H : Row n → ℝ} {e y b m L d : ℝ}

def minimum (e : ℝ) := 3/800+11/100*e

theorem small_num (hb : 3/7 ≤ b) (bb : b ≤ 4/9) (he : 0 ≤ e) (ee : e ≤ 1/8)
    (hm : m = 1/2+(1/2-b)*(1-e)) (hd : 0 ≤ d) (dd : d ≤ 3/5)
    (test : m^3 ≤ e/4+((1+2*m)*d+d^2)*(L+1/16)) : minimum e < L := by
  have lower : 79/144 ≤ m := by
    linarith only [hm,mul_le_mul (by linarith only [bb] : (1:ℝ)/18 ≤ 1/2-b)
      (by linarith only [ee] : (7:ℝ)/8 ≤ 1-e) (by norm_num) (by linarith only [bb])]
  have upper : m ≤ 4/7 := by
    linarith only [hm,mul_le_mul (by linarith only [hb] : 1/2-b ≤ 1/14)
      (sub_le_self 1 he) (by linarith only [ee]) (by norm_num)]
  have m3 := pow_le_pow_left₀ (by norm_num) lower 3
  have u := add_le_add (mul_le_mul (by linarith only [upper] : 1+2*m ≤ 15/7) dd hd
    (by norm_num)) (pow_le_pow_left₀ hd dd 2)
  have dp : 0 ≤ (1+2*m)*d+d^2 := by
    have : 0 ≤ m := by linarith only [lower]
    positivity
  by_contra! h
  have v : L+1/16 ≤ 7/400+1/16 := by unfold minimum at h; linarith only [h,ee]
  linarith only [m3,test,ee,mul_le_mul_of_nonneg_left v dp,
    mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ 7/400+1/16 by norm_num)]

theorem large_num (bb : b ≤ 4/9) (he : 1/8 ≤ e) (ee : e ≤ 13/25)
    (yy : y ≤ 1/3) (test : Pay b y e ≤ L + (1-e)/4/4) : minimum e < L := by
  have hi : 0 ≤ 1-e := by linarith only [ee]
  have delta : 1/18 ≤ 1/2-b := by linarith only [bb]
  have d0 : 0 ≤ 1/2-b := by linarith only [bb]
  have m : (1:ℝ)/2 ≤ 1/2+(1/2-b)*(1-e) := le_add_of_nonneg_right (mul_nonneg d0 hi)
  have t := mul_le_mul (mul_le_mul (by linarith only [yy] : 5/3 ≤ 2-y) m
    (by norm_num) (by linarith only [yy])) delta (by norm_num)
    (mul_nonneg (by linarith only [yy]) (by linarith only [m]))
  have a : 7/24*e+5/108 ≤ (3-2*y)/8*e+(2-y)*(1/2+(1/2-b)*(1-e))*(1/2-b) := by
    linarith only [t,mul_le_mul_of_nonneg_right yy (show 0 ≤ e by linarith only [he])]
  have q : minimum e < (1-e)*(7/24*e+5/108-1/16) := by
    unfold minimum
    linarith only [he,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ee)]
  dsimp only [Pay] at test
  linarith only [q,test,mul_le_mul_of_nonneg_left a hi]

theorem first (p : Obstruction 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    minimum (excess r G H) < lowWeight 3 r ^ 2 * energy 2 r G H := by
  have t : 2 ≤ r := by omega
  obtain ⟨hb,bb,_⟩ := Weights.four_bounds hr
  rcases le_total (excess r G H) (1/8) with he|he
  · have hm := p.test_average (by omega : r ≤ n)
    rw [upWeight,Weights.two_eq t,show (1:ℝ)-1/2=1/2 by norm_num] at hm
    exact small_num hb bb (excess_pos p.toPair hr pop) he hm
      (rate_pos t (by omega : r < n)).le (three_rates hr pop).2.2 (joint_lower p.toPair hr pop)
  have y : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have b := (pay_tests p.toOnLine hr pop).2
  exact large_num bb he (clique p hr pop).1.le y
    (b.trans (add_le_add_right (div_le_div_of_nonneg_right (light p hr pop)
      (show (0:ℝ) ≤ 4 by norm_num)) _))

theorem density_energy (p : Obstruction 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    eMin 3 r ≤ excess r G H ∧ excess r G H ≤ 61/100 ∧ 33/125 ≤ mean (r-1) H ∧
    1/1000 ≤ energy 2 r G H ∧ energy 2 r G H ≤ 9/4 ∧
    3/800+11/100*excess r G H ≤ lowWeight 3 r ^ 2 * energy 2 r G H := by
  have h := first p hr pop
  have t : 2 ≤ r := by omega
  have u := low_pos (k := 3) (by decide) t
  obtain ⟨hb,bb,_⟩ := Weights.four_bounds hr
  obtain ⟨l,q⟩ := clique p hr pop
  refine ⟨p.edge (by decide) t pop,by linarith only [l],q.le,?_,
    p.energy_cap (k := 2) le_rfl t (by omega) (by linarith only [hb]),h.le⟩
  apply le_of_mul_le_mul_left _ (pow_pos u 2)
  unfold minimum at h
  linarith only [h,excess_pos p.toPair hr pop,pow_le_pow_left₀ u.le bb 2]

#print axioms first
#print axioms density_energy
end Erdos1020.Slice.Ordered
