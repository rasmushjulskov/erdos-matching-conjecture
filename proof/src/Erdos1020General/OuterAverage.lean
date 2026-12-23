import Erdos1020General.OuterOmit

/-! The two loss ratios cancel the exterior means. The residual is
quadratic in the reciprocal number of marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def markShift (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (i : Fin n) :=
  (price m r-atMark m r M T G H i T)/xParam m

def shiftAvg (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  avg M (markShift m r M T G H)

theorem shift_avg (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    shiftAvg m r M T G H*xParam m = barDebt m r M T G H T-W m r G H T := by
  unfold shiftAvg markShift
  rw [price_div,avg_sub,avg_const (mark_ne p),← markMean,
    bar_eq p,div_mul_cancel₀ _ (x_pos p.hm).ne']
  ring

theorem upper_lost (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    (1-lowerFail (m+1) r)*(price m r*lost r (T.card-r+1) M (ind G) T) ≤
    (1-lowerFail m r)*lossTop m r T G H := by
  have hm := p.hm
  have hr := p.hr
  have a : 2 ≤ m+1 := by omega
  have b : 2 ≤ r := by omega
  have l := lost_le p le_rfl (ind_range G) T
  have u := p.old.1
  rw [p.size] at u
  rw [u,avoid,show m-1+(T.card-r+1)=m*r-1 by
    have := p.after.2; have := p.size; omega] at l
  rw [p.before.1] at l
  rw [(p.pay o).1,← price_eq a b,← price_eq hm b]
  linarith only [mul_le_mul_of_nonneg_left l
    (mul_nonneg (price_pos a b).le (price_pos hm b).le)]

theorem lower_lost (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    lowerFail (m+1) r*lost (r-1) (T.card-r+1) M H T ≤ lowerFail m r*lossLow m r T G H := by
  have h := p.after.2
  have a := p.hm
  have b := p.size
  have v := p.old.2
  have l := lost_le p (Nat.sub_le r 1) o.range T
  rw [b] at v
  rw [v,avoid,show m-1+(T.card-r+1)=m*r-1 by omega,p.before.2] at l
  rw [(p.pay o).2]
  linarith only [l]

theorem cancel {E F W₀ W₁ u v c : ℝ} (e0 : 0 < E) (e1 : E < 1)
    (a : (1-E)*W₀ ≤ (1-F)*((1-E)*u-c)) (b : E*W₁ ≤ F*(E*v+c)) :
    (1-E)*(W₀+W₁-((1-F)*u+F*v)) ≤ (F/E-1)*c := by
  apply le_of_mul_le_mul_left _ e0
  have h : E*(F/E-1) = F-E := by field_simp
  linarith only [congrArg (· * c) h,mul_le_mul_of_nonneg_left a e0.le,
    mul_le_mul_of_nonneg_left b (sub_pos.mpr e1).le]

theorem cancellation (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    (1-lowerFail (m+1) r)*(shiftAvg m r M T G H*xParam m) ≤
      (lowerFail m r/lowerFail (m+1) r-1)*
        (upWeight (m+1) r*(excess r G H-eMin (m+1) r)) := by
  have hm := p.hm
  have hr := p.hr
  rw [shift_avg p,bar_debt p,W]
  exact cancel (lower_pos (by omega) (by omega)) (lower_lt (by omega) (by omega))
    (upper_lost p o) (lower_lost p o)

theorem second_order (hm : 96 ≤ m) (hr : 3 ≤ r) :
    lowerFail m r/lowerFail (m+1) r-1 ≤ 13/25*(xParam m)^2 := by
  apply (ratio_le (by omega : 2 ≤ m) hr).trans
  have a : (96:ℝ) ≤ m := by exact_mod_cast hm
  have e : 0 < 2*(m:ℝ)*(m-1)-1 := by nlinarith only [a,sq_nonneg ((m:ℝ)-96)]
  rw [xParam]
  field_simp
  nlinarith only [a,sq_nonneg ((m:ℝ)-96)]

theorem shift_cap (p : Frame m r M T) (o : OnLine (m+1) r G H) (hm : 96 ≤ m)
    (l : eMin (m+1) r ≤ excess r G H) (u : excess r G H ≤ eMin (m+1) r+1/10) :
    shiftAvg m r M T G H ≤ xParam m*(13/250*upWeight (m+1) r/(1-lowerFail (m+1) r)) := by
  have hr := p.hr
  have z := (up_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).le
  have q := (cancellation p o).trans (mul_le_mul (second_order hm hr)
    (mul_le_mul_of_nonneg_left (show excess r G H-eMin (m+1) r ≤ 1/10 by
      linarith only [u]) z) (mul_nonneg z (sub_nonneg.mpr l)) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr (lower_lt (by omega) (by omega)))]
  apply le_of_mul_le_mul_right _ (x_pos p.hm)
  linarith only [q]

#print axioms shift_avg
#print axioms upper_lost
#print axioms lower_lost
#print axioms cancellation
#print axioms second_order
#print axioms shift_cap
end Erdos1020.Slice.Traces.Outer
