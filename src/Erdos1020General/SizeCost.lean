import Erdos1020General.DrawAudit

/-! A common bound for label sizes and draw costs, including two and three marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

theorem Frame.inflated (p : Frame m r M T) : inflation n r ≤ 1 + xParam m := by
  have hm := p.hm
  have hr := p.hr
  have hn := (off_size hm (by omega) p.ground).2.1
  have pos : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
  have size : (n:ℝ) = ((m:ℝ)+1)*r-1 := by
    have v : 1 ≤ (m+1)*r := Nat.mul_pos (by omega) (by omega)
    rw [p.ground,Nat.cast_sub v]
    push_cast
    rfl
  rw [inflation,xParam,div_le_iff₀ pos]
  field_simp
  rw [size]
  linarith only [show (2:ℝ) ≤ m by exact_mod_cast hm]

theorem Frame.uniform_cost (p : Frame m r M T) :
    let b := lowWeight (m+1) r
    let f := inflation n r
    f*(1-b) ≤ 5/2*b ∧ f*(1/4) ≤ 45/16*b^2 := by
  have h := p.inflated
  have hr := p.hr
  have hm := p.hm
  have a := (up_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).le
  have z (b f a d : ℝ) (hb : a ≤ b) (hu : 0 ≤ 1-b) (hf : f ≤ d) (ha : 0 ≤ a)
      (hd : 0 ≤ d) (u : d*(1-a) ≤ 5/2*a) (w : d*(1/4) ≤ 45/16*a^2) :
      f*(1-b) ≤ 5/2*b ∧ f*(1/4) ≤ 45/16*b^2 := by
    have e : f*(1-b) ≤ d*(1-a) := mul_le_mul hf (sub_le_sub_left hb _) hu hd
    exact ⟨by linarith only [e,hb,u],by linarith only [hf,w,pow_le_pow_left₀ ha hb 2]⟩
  rcases hm.eq_or_lt with h2|h2
  · subst m
    exact z _ _ (3/7) (3/2) (Weights.four_bounds hr).1 a
      (by norm_num [xParam] at h; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases (show 3 ≤ m by omega).eq_or_lt with h3|h3
  · subst m
    exact z _ _ (39/100) (4/3) (Weights.four_bounds hr).2.2.1 a
      (by norm_num [xParam] at h; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) (by exact_mod_cast (show 4 ≤ m by omega) :
    (4:ℝ) ≤ m)
  exact z _ _ (1/3) (5/4) (Weights.third (by omega) (by omega)) a
    (by unfold xParam at h; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem Frame.excess_range (p : Frame m r M T) (o : Pair (m+1) r G H) :
    0 ≤ excess r G H ∧ excess r G H ≤ 1 := by
  have u := p.hr
  rw [← gap_mean (off_size p.hm (by omega) p.ground).2.1.le]
  exact (o.gap_prob (by omega)).mean_range

theorem Frame.test_range (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    1/2 ≤ mean r (upperTest m r G H) ∧ mean r (upperTest m r G H) ≤ 1-lowWeight (m+1) r := by
  have hr := p.hr
  have h := p.excess_range o.toPair
  have d := weight_change p.hm (by omega : 2 ≤ r)
  rw [o.test_average (off_size p.hm (by omega) p.ground).2.1.le,upWeight]
  exact ⟨by linarith only [weight_half p.hm (by omega : 2 ≤ r),
      mul_nonneg d (sub_nonneg.mpr h.2)],by linarith only [mul_nonneg d h.1]⟩

theorem Frame.uniform_label (p : Frame m r M T) (o : OnLine (m+1) r G H) (i : Fin n) :
    |label m r G H i| ≤ 5/2 := by
  have hm := p.hm
  have hr := p.hr
  have hn := (off_size hm (by omega) p.ground).2.1
  have t := p.test_range o
  have a := siteMean_range (o.blend_prob (by omega) m hm) (by omega) hn.le i
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have f := inflation_pos (by omega) hn
  rw [label_formula (by omega) hn,abs_div,abs_of_pos b,div_le_iff₀ b,abs_mul,abs_of_pos f]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_le.mpr ?_) f.le) p.uniform_cost.1
  constructor <;> linarith only [a.1,a.2,t.1,t.2]

theorem Frame.uniform_energy (p : Frame m r M T) (o : Pair (m+1) r G H) :
    inflation n r * energy m r G H ≤ 45/16 := by
  have hm := p.hm
  have hr := p.hr
  have hn := (off_size hm (by omega) p.ground).2.1
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have e := mul_le_mul_of_nonneg_left (o.quarter_energy hm (by omega) hn)
    (inflation_pos (by omega) hn).le
  apply le_of_mul_le_mul_right _ (pow_pos b 2)
  linarith only [e,p.uniform_cost.2]

#print axioms Frame.inflated
#print axioms Frame.uniform_label
#print axioms Frame.uniform_energy
end Erdos1020.Slice.Traces
