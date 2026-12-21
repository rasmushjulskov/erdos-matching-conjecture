import Erdos1020General.AnchorOff

/-! The disjoint form on the two count indicators. These entries are
kept finite at the accumulating endpoint of the reciprocal row count. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r d : ℕ} {M T : Row n} {a : ℝ}

def diffRate (n m r : ℕ) := (failure (m+1) r-failure m r)/rate n r

theorem D_symmetric (hr : 2 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    ip r (D r f) g = ip r (D r g) f := by
  apply mul_left_cancel₀ (rate_pos hr hn).ne'
  rw [D_pair hr hn,D_pair hr hn,mul_comm (mean r f)]
  congr 1
  unfold ip space
  rw [comm _ _ g,dotK]
  exact comm _ _ _

theorem D_mask (hr : 2 ≤ r) (hn : r < n) (f : Row n → ℝ)
    (h : ∀ X ∈ space r (Fin n), countMark M X = d → K r univ f X = a) :
    ip r (D r f) (mask M d) = mean r (mask M d)*((mean r f-a)/rate n r) := by
  have e : ip r (K r univ f) (mask M d) = a * mean r (mask M d) := by
    unfold ip dot mean
    rw [← avg_mul_left]
    refine avg_congr fun X hx => ?_
    unfold mask
    split
    · rename_i cnt
      rw [h X hx cnt]
    simp
  apply mul_left_cancel₀ (rate_pos hr hn).ne'
  rw [D_pair hr hn,e]
  field_simp [ne_of_gt (rate_pos hr hn)]

theorem Frame.mask_D00 (p : Frame m r M T) :
    ip r (D r (mask M 0)) (mask M 0) =
      failure (m+1) r*(diffRate n m r + (1-xParam m*(1/(r:ℝ)))*lowerFail m r) := by
  have hr := p.hr
  have hm := p.hm
  have e : xParam m / rate n r = 1-xParam m*(1/(r:ℝ)) := by
    have q := (off_size p.hm (show 2 ≤ r by omega) p.ground).1
    have h : 0 < (n-r:ℕ) := by have := p.within; omega
    rw [rate,div_div_eq_mul_div,q,Nat.cast_sub (show 1 ≤ m*r by have := Nat.mul_le_mul_left m hr; omega),
      Nat.cast_mul,Nat.cast_one,xParam]
    field_simp
  rw [D_mask (by omega) p.within _ (fun _ hx cnt => p.away_zero hx cnt),p.mask_rates.1,
    diffRate,← e]
  ring

theorem Frame.mask_D01 (p : Frame m r M T) :
    ip r (D r (mask M 0)) (mask M 1) = lowerFail (m+1) r*diffRate n m r := by
  have hr := p.hr
  rw [D_mask (by omega) p.within _ (fun _ hx cnt => (p.away_one hx cnt).1),
    p.mask_rates.1,p.mask_rates.2,diffRate]

theorem Frame.mask_D11 (p : Frame m r M T) :
    ip r (D r (mask M 1)) (mask M 1) =
      lowerFail (m+1) r*diffRate n m r/(1-1/(r:ℝ)) := by
  have hr := p.hr
  have hm := p.hm
  have e : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  have hz : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [D_mask (by omega) p.within _ (fun _ hx cnt => (p.away_one hx cnt).2),
    p.mask_rates.2,diffRate,fail_eq (by omega) (by omega),fail_eq hm (by omega),
    ← mul_sub, mul_div_assoc,← mul_div_assoc,div_right_comm]
  field_simp

theorem lower_fraction (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowerFail m r = lowWeight m r/(1-1/(r:ℝ)+lowWeight m r*(1/(r:ℝ))) := by
  have u := low_pos hm hr
  have a : 0 < 1-1/(r:ℝ) := sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1<r by omega)))
  have e := weight_identity hm hr
  rw [fail_eq hm hr,upWeight] at e
  rw [eq_div_iff (by positivity)]
  linarith only [e]

theorem diff_stable (hm : 2 ≤ m) (hr : 3 ≤ r) (n : ℕ) :
    diffRate n m r = -((lowWeight m r-lowWeight (m+1) r)/rate n r)*(1-1/(r:ℝ))^2/
      ((1-1/(r:ℝ)+lowWeight m r*(1/(r:ℝ)))*(1-1/(r:ℝ)+lowWeight (m+1) r*(1/(r:ℝ)))) := by
  have h : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have a := low_pos hm h
  have b := low_pos k h
  have t : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  rw [diffRate,fail_eq k h,fail_eq hm h,lower_fraction k h,lower_fraction hm h]
  have v : 0 ≤ 1/(r:ℝ) := by positivity
  generalize 1/(r:ℝ) = y at t v ⊢
  by_cases e : rate n r=0
  · simp [e]
  field_simp
  ring

#print axioms D_symmetric
#print axioms Frame.mask_D00
#print axioms Frame.mask_D01
#print axioms Frame.mask_D11
#print axioms diff_stable
end Erdos1020.Slice.Traces
