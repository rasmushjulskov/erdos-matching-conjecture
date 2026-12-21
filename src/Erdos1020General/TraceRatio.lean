import Erdos1020General.TraceMass

/-! The off-row price for the upper layer is at most that of the lower
layer. This preserves the cancellation in the local test. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r p : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def price (m r : ℕ) := upWeight m r / lowWeight m r

theorem price_pos (hm : 2 ≤ m) (hr : 2 ≤ r) : 0 < price m r :=
  div_pos (up_pos hm hr) (low_pos hm hr)

theorem normalized (hm : 2 ≤ m) (hr : 2 ≤ r) :
    deficit m r p M G H T = price m r*loss r p M (ind G) T + loss (r-1) p M H T := by
  rw [deficit,charge,Score,add_div,mul_div_cancel_left₀ _ (low_pos hm hr).ne',
    price,div_mul_eq_mul_div]

theorem price_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    price m r * failure m r = 1-lowerFail m r := by
  rw [price,div_mul_eq_mul_div,weight_identity hm hr,mul_div_cancel_left₀ _ (low_pos hm hr).ne']

theorem compare_cost (hm : 2 ≤ m) (hr : 3 ≤ r) :
    price m r * (1-dOff m r) ≤ adj m r*price (m+1) r*(1-failure (m+1) r) := by
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have ef := lower_drop b s
  have ff := lower_lt b s
  have e := lower_pos k s
  have t := (x_pos b).le
  have z : 0 ≤ 1-eOff m r := by
    unfold eOff
    exact sub_nonneg.mpr ((mul_le_of_le_one_left (lower_pos b s).le
      (sub_le_self _ t)).trans ff.le)
  have f : lowerFail (m+1) r*(1-lowerFail m r)*(1-dOff m r) ≤
      lowerFail m r*(1-eOff m r)*(1-failure (m+1) r) := by
    have q := mul_nonneg (sub_nonneg.mpr ef) z
    unfold dOff eOff at *
    rw [fail_eq k s]
    linarith only [q,mul_nonneg (mul_nonneg (mul_nonneg e.le t)
      (show 0 ≤ 1/(r:ℝ) by positivity)) (sq_nonneg (lowerFail m r))]
  have e1 := price_eq b s
  have e2 := price_eq k s
  have t1 := adj_eq b s
  apply le_of_mul_le_mul_right _ (mul_pos (failure_pos b s) (failure_pos k s))
  calc
    _ = (1-lowerFail m r)*(1-dOff m r)*failure (m+1) r := by
      rw [← e1]; ring
    _ ≤ (1-eOff m r)*(1-failure (m+1) r)*failure m r := by
      rw [fail_eq k s,fail_eq b s] at *
      linarith only [mul_le_mul_of_nonneg_left f
        (show 0 ≤ 1-1/(r:ℝ) by linarith only [denom hr])]
    _ = _ := by rw [← t1,← e2]; ring

theorem Frame.deficit_bound (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    deficit m r (T.card-r) M G H T ≤ adj m r * mass m r G H T := by
  have hr := p.hr
  have hm := p.hm
  have h := p.room
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have g : loss r (T.card-r) M (ind G) T * (1-avoid r M.card T.card) ≤
      loss r T.card M (ind G) T * (1-avoid r M.card (T.card-r)) :=
    shift_loss p.order (decreasing_ind o.shifted) (by omega) (by omega)
  have l : loss (r-1) (T.card-r) M H T * (1-avoid (r-1) M.card T.card) ≤
      loss (r-1) T.card M H T * (1-avoid (r-1) M.card (T.card-r)) :=
    shift_loss p.order o.dec (by omega) (by omega)
  rw [p.old.1,p.fresh.1,← dOff] at g
  rw [p.old.2,p.fresh.2,← eOff,← adj_eq b s] at l
  have e : deficit (m+1) r T.card M G H T = mass m r G H T := by
    rw [deficit,p.balance o,mul_div_cancel_left₀ _ (low_pos k s).ne']
  rw [← e,normalized b s,normalized k s,mul_add]
  apply add_le_add
  · have a : 0 < 1-failure (m+1) r := by
      have u := lower_lt k s
      have f := lower_pos k s
      rw [fail_eq k s]
      exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left f.le
        (sub_le_self _ (by positivity))) u)
    apply le_of_mul_le_mul_right _ a
    linarith only [mul_le_mul_of_nonneg_left g (price_pos b s).le,
      mul_le_mul_of_nonneg_right (compare_cost hm hr) (loss_nn (ind_range G) M T r T.card)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (lower_lt k s))
  linarith only [l]

#print axioms compare_cost
#print axioms Frame.deficit_bound
end Erdos1020.Slice.Traces
