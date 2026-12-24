import Erdos1020General.OuterShadow

/-! The two-layer singleton budget and the fractional shadow bound in
the normalization of the exterior test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

theorem shadow_solve {u v w E y : ℝ} (e0 : 0 < E) (e1 : E < 1)
    (y0 : 0 ≤ y) (y1 : y < 1) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (vu : v ≤ u)
    (eq : w = (1-E)*u+E*v) (h : v*(1-u) ≤ (1-y)*u*(1-v)) :
    w/(1-y*E*(1-w)) ≤ u ∧ v ≤ w*(1-y*(1-w))/(1-y*E*(1-w)) := by
  have wu : v ≤ w := by linarith only [eq,mul_nonneg (sub_pos.mpr e1).le (sub_nonneg.mpr vu)]
  have te : y*E < 1 := (mul_le_of_le_one_right y0 e1.le).trans_lt y1
  have den : 0 < 1-y*E*(1-w) := sub_pos.mpr
    ((mul_le_of_le_one_right (mul_nonneg y0 e0.le) (sub_le_self _ (v0.trans wu))).trans_lt te)
  have f : v ≤ u*(1-y*(1-w)) := by
    linarith only [h,mul_nonneg (mul_nonneg y0 u0) (sub_nonneg.mpr wu)]
  rw [div_le_iff₀ den,le_div_iff₀ den]
  refine ⟨?_,?_⟩
  · linarith only [eq,mul_le_mul_of_nonneg_left f e0.le]
  · linarith only [congrArg (· * (1-y*(1-w))) eq,mul_le_mul_of_nonneg_left f
      (sub_pos.mpr e1).le]

theorem density_bounds (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let w := mass m r G H T
    let y := 1/(r:ℝ)
    let E := lowerFail (m+1) r
    w/(1-y*E*(1-w)) ≤ avg (layer r T) (ind G) ∧
    avg (layer (r-1) T) H ≤ w*(1-y*(1-w))/(1-y*E*(1-w)) := by
  have hm := p.hm
  have hr := p.hr
  have ht := p.room
  exact shadow_solve (lower_pos (by omega) (by omega)) (lower_lt (by omega) (by omega))
    (by positivity) (by linarith only [denom hr]) (avg_range fun X _ => ind_range G X).1
    (avg_range fun X _ => o.range X).1 (p.lower_mean o) (gain_mean (by omega) _ _ _)
    (shadow p o)

theorem top_fee (hm : 2 ≤ m) (hr : 3 ≤ r) :
    feeTop m r = (1-lowerFail (m+1) r)/(1-1/(r:ℝ)) := by
  have a := price_eq (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [fail_eq (by omega) (by omega)] at a
  apply (eq_div_iff (by linarith only [denom hr] : 1-1/(r:ℝ) ≠ 0)).2
  rw [feeTop]
  linarith only [a]

theorem low_fee (hm : 2 ≤ m) (hr : 3 ≤ r) :
    feeLow m r = lowerFail (m+1) r/(1+xParam m/((r:ℝ)-1)) := by
  have a : (0:ℝ) < m := by positivity
  have b : 0 < (r:ℝ)-1 := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [feeLow,retention,xParam]
  have c : 0 < (m:ℝ)*((r:ℝ)-1)+1 := by positivity
  have d : 0 < 1+1/(m:ℝ)/((r:ℝ)-1) := by positivity
  field_simp

def shareOne (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  (feeTop m r*single r M (ind G) T + feeLow m r*single (r-1) M H T)/mass m r G H T

theorem single_budget (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (pos : 0 < mass m r G H T) :
    single r M (ind G) T ≤ single (r-1) M H T ∧
    0 ≤ shareOne m r M T G H ∧ shareOne m r M T G H ≤ 1 ∧
    feeLow m r*single (r-1) M H T ≤ lossLow m r T G H ∧
    feeTop m r*single r M (ind G) T+feeLow m r*single (r-1) M H T =
      shareOne m r M T G H*mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  have ht := p.room
  have a := (single_range (ind_range G) r M T).1
  have b := (single_range o.range (r-1) M T).1
  have c := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have u := price_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have v : 0 ≤ retention m r := by
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    rw [retention]
    have := sub_nonneg.mpr hr'
    positivity
  unfold shareOne
  refine ⟨single_increase o.toPair (by omega) (by omega) p.order.disjoint,?_,
    (div_le_one pos).mpr (p.singletons o),(p.fees o).2,(div_mul_cancel₀ _ pos.ne').symm⟩
  rw [feeLow,feeTop]
  positivity

#print axioms shadow_solve
#print axioms density_bounds
#print axioms top_fee
#print axioms low_fee
#print axioms single_budget
end Erdos1020.Slice.Traces.Outer
