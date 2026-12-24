import Erdos1020General.RankEndpoint
import Erdos1020General.SizeAnchor
import Erdos1020General.SizeCost

/-! The marked average is below the point ceiling. Charge the upper and lower deficits against the exterior mass. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

theorem ordered_weight (hm : 2 ≤ m) (hr : 3 ≤ r) :
    lowWeight (m+1) r ≤ lowWeight m r := by
  apply sub_nonneg.mp
  exact le_trans (by positivity) (Weights.delta hm (by omega))

theorem debit_top (hm : 4 ≤ m) (hr : 3 ≤ r) : 1-xParam m^2 ≤ paidUpper m r := by
  have b := up_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have e : lowWeight (m+1) r ≤ upWeight (m+1) r := by
    unfold upWeight
    linarith only [Weights.upper (by omega : 4 ≤ m+1) (by omega : 2 ≤ r)]
  rw [paidUpper,le_div_iff₀ b]
  have z := (Weights.delta_cap hm (by omega : 2 ≤ r)).trans
    (mul_le_mul_of_nonneg_right e (sq_nonneg _))
  unfold upWeight at z ⊢
  unfold xParam
  linarith only [z]

theorem debit_low (hm : 2 ≤ m) (hr : 3 ≤ r) : gap m r ≤ lowerDebit m r := by
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [lowerDebit,le_div_iff₀ b,mul_comm]
  exact mul_le_mul_of_nonneg_right (ordered_weight hm hr) (gap_positive hm hr).le

theorem mark_loss (f : Frame m r M T) (o : OnLine (m+1) r G H) {d : ℝ}
    (a : d ≤ paidUpper m r) (b : d ≤ lowerDebit m r) :
    d * mass m r G H T ≤ markScale n m r*(pointCap m r G H-markMean m r M G H) := by
  have hr := f.hr
  have hm := f.hm
  have hz : 0 ≤ lossTop m r T G H := by
    rw [(f.pay o).1]
    exact mul_nonneg (price_pos (by omega) (by omega)).le (loss_nn (ind_range G) _ _ _ _)
  have hw : 0 ≤ lossLow m r T G H := by
    rw [(f.pay o).2]
    exact loss_nn o.range _ _ _ _
  have h := f.fees o
  have p := debit_pos hm (by omega : 2 ≤ r)
  apply le_trans _ (f.sum_loss o).1
  rw [← f.spent,mul_add]
  exact add_le_add
    (mul_le_mul a (by linarith only [h.1]) hz p.2.2.le)
    (mul_le_mul b (by linarith only [h.2]) hw p.2.1.le)

theorem marked_cap (q : Scene m r M T G H) {d : ℝ}
    (z : 0 ≤ d) (a : d ≤ 1-xParam m^2) (b : d ≤ gap m r) :
    markMean m r M G H ≤ pointCap m r G H - d*(13/50) := by
  have p := q.f
  have hm := q.hm
  have e := (mul_le_mul_of_nonneg_left q.marks.le z).trans (mark_loss p q.o
    (a.trans (debit_top (by omega) p.hr)) (b.trans (debit_low p.hm p.hr)))
  have l : 0 ≤ pointCap m r G H-markMean m r M G H := by
    apply nonneg_of_mul_nonneg_right ((mul_nonneg z (by norm_num : (0:ℝ) ≤ 13/50)).trans e)
    exact mul_pos p.kap_pos (by positivity)
  have t := e.trans (mul_le_of_le_one_left l p.mark_scale_le)
  linarith only [t]

#print axioms debit_top
#print axioms debit_low
#print axioms mark_loss
#print axioms marked_cap
end Erdos1020.Slice.Traces.Low
