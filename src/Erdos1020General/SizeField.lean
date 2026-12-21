import Erdos1020General.SizeBudget

/-! The two fields and the normalized disjoint operator on the full upper layer. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

theorem Frame.norm_D (p : Frame m r M T) (f : Row n → ℝ) :
    ip r (D r f) (D r f) ≤ cov r f f := by
  have hr := p.hr
  have h := (projected_fin hr p.room_all f).square_bound
    (hi_le_lo hr (show r ≤ n-r by have := p.room_all; omega))
  have a : lo r (n-r) ≤ 1 := (lo_bound p.hm hr p.ground).trans ((x_half p.hm).trans (by norm_num))
  have b : lo r (n-r)^2 ≤ 1 := by nlinarith only [lo_nonneg r (n-r),a]
  have z := (linear_size (by omega) p.within f).2
  exact sub_le_sub_iff_right _ |>.mp (h.trans (mul_le_of_le_one_left (sub_nonneg.mpr z) b))

theorem Frame.small_change (p : Frame m r M T) :
    lowWeight m r-lowWeight (m+1) r ≤ 1/2*lowWeight (m+1) r*xParam m := by
  have hr := p.hr
  have hm := p.hm
  have a := Weights.four_bounds hr
  rcases hm.eq_or_lt with h2|h2
  · subst m
    rw [Weights.two_eq (by omega)]
    norm_num [xParam]
    linarith only [a.1]
  rcases (show 3 ≤ m by omega).eq_or_lt with h3|h3
  · subst m
    norm_num [xParam]
    linarith only [a.2.1,a.2.2.1]
  refine (Weights.delta_cap h3 (by omega : 2 ≤ r)).trans ?_
  have z := mul_le_mul_of_nonneg_left (x_half hm) (mul_nonneg
    (low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).le (x_pos hm).le)
  unfold xParam at *
  linarith only [z]

theorem Frame.small_shift (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    |avgSlack m r G H| ≤ 1/2 := by
  have hr := p.hr
  have hm := p.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have f := rate_pos (by omega : 2 ≤ r) p.within
  have e := p.excess_range o.toPair
  have d := weight_change hm (by omega : 2 ≤ r)
  have a : xParam m ≤ rate n r := by
    have q := inverse_rate hm (by omega) p.ground
    rw [div_eq_iff f.ne'] at q
    unfold xParam
    linarith only [q,show 0 ≤ 1/(m:ℝ)*(1/(r:ℝ))*rate n r by positivity]
  rw [o.slack_mean p.within.le,abs_div,abs_of_pos (mul_pos f b),abs_mul,abs_neg,abs_of_nonneg d,
    abs_of_nonneg (sub_nonneg.mpr e.2),div_le_iff₀ (mul_pos f b)]
  exact (mul_le_of_le_one_right d (sub_le_self _ e.1)).trans
    (p.small_change.trans (by linarith only [mul_le_mul_of_nonneg_left a b.le]))

theorem Frame.norm_U (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    ip r (slack m r G H) (slack m r G H) ≤ 5/2 := by
  have hr := p.hr
  have hm := p.hm
  have w := (p.norm_D _).trans (o.blend_prob (by omega) m hm).quarter
  rw [p.field_centered] at w
  have b : 1/9 ≤ lowWeight (m+1) r ^ 2 := by
    nlinarith only [Weights.third (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)]
  have l := pow_le_pow_left₀ (abs_nonneg _) (p.small_shift o) 2
  rw [sq_abs] at l
  have h : ip r (slack m r G H) (slack m r G H) - avgSlack m r G H ^ 2 ≤ 9/4 :=
    le_of_mul_le_mul_left (w.trans (by linarith only [b])) (by linarith only [b])
  linarith only [h,l]

theorem Frame.norm_J (p : Frame m r M T) (o : Pair (m+1) r G H) :
    ip r (secondField r H) (secondField r H) ≤ 1/4 := by
  have t : Probability r (nested (r-1) H) :=
    fun X _ => avg_range fun Y _ => o.range Y
  rw [second_eq p.within.le]
  exact (p.norm_D _).trans t.quarter

theorem Frame.norm_fields (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (f : Row n → ℝ) (hf : f = slack m r G H ∨ f = secondField r H) :
    mean r (fun X => f X^2) ≤ 2^2 := by
  simp only [sq]
  change ip r f f ≤ _
  rcases hf with rfl|rfl
  · linarith only [p.norm_U o]
  linarith only [p.norm_J o.toPair]

#print axioms Frame.norm_D
#print axioms Frame.small_shift
#print axioms Frame.norm_U
#print axioms Frame.norm_J
#print axioms Frame.norm_fields
end Erdos1020.Slice.Traces
