import Erdos1020General.MarkCount

/-! Scale the upper charges to put both layers in units of the lower
one. The difference of their expenditures from the star cancels. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def lossTop (m r : ℕ) (T : Row n) (G : Family n) (H : Row n → ℝ) :=
  (1-lowerFail (m+1) r)*avg (layer r T) (ind G) -
    upWeight (m+1) r*(excess r G H-eMin (m+1) r)

def lossLow (m r : ℕ) (T : Row n) (G : Family n) (H : Row n → ℝ) :=
  lowerFail (m+1) r*avg (layer (r-1) T) H +
    upWeight (m+1) r*(excess r G H-eMin (m+1) r)

def feeTop (m r : ℕ) := price (m+1) r * lowerFail (m+1) r
def feeLow (m r : ℕ) := retention m r * lowerFail (m+1) r

theorem Frame.pay (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    lossTop m r T G H = price (m+1) r * loss r T.card M (ind G) T ∧
    lossLow m r T G H = loss (r-1) T.card M H T := by
  have u := p.room
  have hm := p.hm
  have hr := p.hr
  have h : 2 ≤ m+1 := by omega
  have t : 2 ≤ r := by omega
  have a := star_line h t
  have b := failure_ratio h t
  change lowerFail (m+1) r - failure (m+1) r = _ at b
  rw [loss_eq p.order.disjoint (by omega : r ≤ T.card),loss_eq p.order.disjoint (by omega : r-1 ≤ T.card),
    p.all,p.old.1,p.old.2]
  change lossTop m r T G H = price (m+1) r * (1-failure (m+1) r+
    failure (m+1) r*avg (layer r T) (ind G)-mean r (ind G)) ∧
    lossLow m r T G H = 1-lowerFail (m+1) r+lowerFail (m+1) r*avg (layer (r-1) T) H-mean (r-1) H
  rw [o.densities.1,o.densities.2,lossTop,lossLow]
  constructor
  · have c : price (m+1) r*lowWeight (m+1) r = upWeight (m+1) r :=
      div_mul_cancel₀ _ (low_pos h t).ne'
    linarith only [congrArg (price (m+1) r * ·) a,
      congrArg (· * avg (layer r T) (ind G)) (price_eq h t),
      congrArg (· * (excess r G H-eMin (m+1) r)) c]
  rw [upWeight] at a ⊢
  linarith only [a,b]

theorem Frame.fees (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    feeTop m r*single r M (ind G) T ≤ lossTop m r T G H ∧
    feeLow m r*single (r-1) M H T ≤ lossLow m r T G H := by
  have hm := p.hm
  have hr := p.hr
  have h : 1 ≤ M.card := by rw [p.size]; omega
  rw [(p.pay o).1,(p.pay o).2,feeTop,feeLow,← p.singles.2,← p.singles.1,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (singleton_cost (ind_range G) h (by omega) T)
    (price_pos (by omega) (by omega)).le,singleton_cost o.range h (by omega) T⟩

theorem Frame.spent (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    lossTop m r T G H + lossLow m r T G H = mass m r G H T := by
  have h := p.room
  rw [gain_mean (by omega),lossTop,lossLow]
  ring

def markMean (m r : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) :=
  avg M (label m r G H)
def markScale (n m r : ℕ) := kap n r * m

theorem Frame.mark_sum (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    markScale n m r*(pointCap m r G H-markMean m r M G H) =
      upperDebit m r*(∑ i ∈ M, missSite r (ind G) i) +
      lowerDebit m r*(∑ i ∈ M, missSite (r-1) H i) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  simp_rw [← p.point_budget G H]
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,K5M2.sum_eq_card_mul_avg,
    p.size,markMean,markScale]
  ring

theorem Frame.sum_loss (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    paidUpper m r*(2*lossTop m r T G H-feeTop m r*single r M (ind G) T) +
      lowerDebit m r*(2*lossLow m r T G H-feeLow m r*single (r-1) M H T) ≤
      markScale n m r*(pointCap m r G H-markMean m r M G H) ∧
    markScale n m r*(pointCap m r G H-markMean m r M G H) ≤
      r*(paidUpper m r*lossTop m r T G H) + ((r-1:ℕ):ℝ)*(lowerDebit m r*lossLow m r T G H) := by
  have hr := p.hr
  have b : 2 ≤ r := by omega
  have pos := debit_pos p.hm b
  have e := count_bounds p.order.disjoint p.all (ind_range G) r
  have f := count_bounds p.order.disjoint p.all o.range (r-1)
  rw [p.mark_sum,(p.pay o).1,(p.pay o).2,feeTop,feeLow,← p.singles.2,← p.singles.1,
    ← debit_eq p.hm b]
  rw [← debit_eq p.hm b] at pos
  constructor
  · refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left e.1 pos.1.le)
      (mul_le_mul_of_nonneg_left f.1 pos.2.1.le))
    ring
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left e.2 pos.1.le)
    (mul_le_mul_of_nonneg_left f.2 pos.2.1.le)) (le_of_eq ?_)
  ring

#print axioms Frame.pay
#print axioms Frame.fees
#print axioms Frame.spent
#print axioms Frame.sum_loss
end Erdos1020.Slice.Traces
