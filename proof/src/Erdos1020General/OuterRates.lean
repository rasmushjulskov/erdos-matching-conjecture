import Erdos1020General.OuterSum

/-! Compare the mean shifted losses with the original expenditures,
retaining separate costs after the singleton terms are removed. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {s a : ℕ} {f : Row n → ℝ} {c d u : ℝ}

theorem charge_order (p : Frame m r M T) (hs : s ≤ r)
    (dec : Decreasing f) (ran : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (c0 : 0 ≤ c)
    (pos : 0 < weight a s m (chance s m T.card))
    (lim : c*weight a s m (shift m r s T) ≤ u*d*weight a s m (chance s m T.card)) :
    c*paid a s M f T (shift m r s T) ≤ u*(d*paid a s M f T (chance s m T.card)) := by
  have v := cost_order p hs dec a
  have b : 0 ≤ paid a s M f T (chance s m T.card) := paid_nn ran (fun i _ => chance_nn _ _ _ _) T
  apply le_of_mul_le_mul_right _ pos
  linarith only [mul_le_mul_of_nonneg_left v c0,mul_le_mul_of_nonneg_right lim b]

theorem top_old (p : Frame m r M T) :
    weight 1 r m (chance r m T.card) = 1-failure (m+1) r := by
  have u := p.room
  rw [← p.size,weight_one p.order.disjoint (by omega) le_rfl,p.old.1,p.size]

theorem low_old (p : Frame m r M T) :
    weight 1 (r-1) m (chance (r-1) m T.card) = 1-lowerFail (m+1) r := by
  have u := p.room
  rw [← p.size,weight_one p.order.disjoint (by omega) le_rfl,p.old.2,p.size]

theorem top_double (p : Frame m r M T) :
    weight 2 r m (chance r m T.card) = 1-(1+(1-1/(r:ℝ)))*lowerFail (m+1) r := by
  have hm := p.hm
  have hr := p.hr
  have h := top_old p
  have v := p.singles.1
  rw [p.size] at v
  rw [split_weight (by omega) (by omega),v,fail_eq (by omega) (by omega)] at h
  linarith only [h]

theorem low_double (p : Frame m r M T) :
    1-2*lowerFail (m+1) r ≤ weight 2 (r-1) m (chance (r-1) m T.card) := by
  have hm := p.hm
  have hr := p.hr
  have h := low_old p
  have v := p.singles.2
  rw [p.size] at v
  rw [split_weight (by omega) (by omega),v] at h
  have c := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have t : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b : retention m r ≤ 1 := by rw [retention,div_le_one (by positivity)]; linarith
  linarith only [h,mul_le_of_le_one_left c.le b]

theorem scaled_top (hm : 2 ≤ m) (hr : 3 ≤ r) :
    price m r*lowerFail m r ≤ price (m+1) r*lowerFail (m+1) r := by
  have a := price_eq hm (by omega : 2 ≤ r)
  have b := price_eq (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [fail_eq hm (by omega)] at a
  rw [fail_eq (by omega) (by omega)] at b
  apply le_of_mul_le_mul_right _ (by linarith only [denom hr] : 0 < 1-1/(r:ℝ))
  linarith only [a,b,lower_drop hm (by omega : 2 ≤ r)]

theorem rate_top_all (hm : 2 ≤ m) (hr : 3 ≤ r) :
    price m r*lowerFail m r ≤ lowerFail m r/(1-lowerFail (m+1) r)*
      price (m+1) r*(1-failure (m+1) r) := by
  have e := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have f := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have t := price_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have b := lower_drop hm (by omega : 2 ≤ r)
  have s : failure (m+1) r ≤ lowerFail (m+1) r := by
    rw [fail_eq (by omega) (by omega)]
    exact mul_le_of_le_one_left e.le (sub_le_self _ (by positivity))
  apply (scaled_top hm hr).trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr f)]
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul b (sub_le_sub_left s 1) (sub_pos.mpr f).le (e.le.trans b)) t.le]

theorem rate_low_double (p : Frame m r M T) :
    weight 2 (r-1) m (shift m r (r-1) T) ≤
      lowerFail m r*(1-1/((r:ℝ)-1)) := by
  have hm := p.hm
  have hr := p.hr
  have x := (x_pos p.hm).le
  have h := rate_low p
  rw [split_weight (by omega) (by omega),lower_one p] at h
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have a : xParam m ≤ 1 := by
    rw [xParam,div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ m by omega)
  have w : 0 < (r:ℝ)-1-((r:ℝ)-2)*xParam m := by
    linarith only [mul_le_of_le_one_right (by linarith : 0 ≤ (r:ℝ)-2) a]
  have z : lowerFail m r/((r:ℝ)-1) ≤ firstLow m r :=
    div_le_div_of_nonneg_left (lower_pos hm (by omega)).le w
      (sub_le_self _ (mul_nonneg (by linarith) x))
  rw [mul_sub,mul_one,mul_one_div]
  linarith only [h,z]

#print axioms charge_order
#print axioms top_old
#print axioms low_old
#print axioms top_double
#print axioms low_double
#print axioms scaled_top
#print axioms rate_top_all
#print axioms rate_low_double
end Erdos1020.Slice.Traces.Outer
