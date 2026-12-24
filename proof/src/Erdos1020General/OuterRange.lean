import Erdos1020General.OuterLast

/-! Uniform upper bounds on the two nonnegative difference terms.
The upper and lower masses give two prices for the mean. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

theorem marked_mean (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    avg (layer r T) (markedLoss m r M T G H) = markedLoss m r M T G H T := by
  have ht := p.room
  have t : r ≤ T.card := by omega
  unfold markedLoss
  rw [avg_add,avg_mul_left,paid_marginal le_rfl t,paid_marginal (Nat.sub_le r 1) t]

theorem marked_nonneg (p : Frame m r M T) (o : Pair (m+1) r G H) (X : Row n) :
    0 ≤ markedLoss m r M T G H X := by
  have hr := p.hr
  refine add_nonneg (mul_nonneg (price_pos p.hm (by omega)).le
    (paid_nn (ind_range G) ?_ X)) (paid_nn o.range ?_ X)
  · rw [p.size]; exact fun _ h => shift_nn p le_rfl h
  · rw [p.size]; exact fun _ h => shift_nn p (Nat.sub_le r 1) h

theorem hit_nonneg (p : Frame m r M T) (o : Pair (m+1) r G H) (X : Row n) :
    0 ≤ exteriorHit m r G H X := by
  have hr := p.hr
  exact mul_nonneg (lower_pos p.hm (by omega)).le (add_nonneg
    (mul_nonneg (price_pos p.hm (by omega)).le (avg_range fun Y _ => ind_range G Y).1)
    (avg_range fun Y _ => o.range Y).1)

theorem ranges (p : Frame m r M T) (o : Pair (m+1) r G H) (hx : X ∈ layer r T) :
    (0 ≤ markedLoss m r M T G H X ∧ markedLoss m r M T G H X ≤ xi m r) ∧
    (0 ≤ delta m r M T G H X ∧ delta m r M T G H X ≤ xi m r) := by
  have z := delta_nonneg p o (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hx).2.ge
  have a := marked_nonneg p o X
  have b := hit_nonneg p o X
  have h := delta_eq p G H X
  exact ⟨⟨a,by linarith only [h,z,b]⟩,⟨z,by linarith only [h,a,b]⟩⟩

def offer (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  min (firstPrice m r) (secondPrice m r*(1-shareOne m r M T G H)+
    firstLow m r*(single (r-1) M H T/mass m r G H T))

theorem offered (p : Frame m r M T) (o : OnLine (m+1) r G H) (g : Guards m r)
    (pos : 0 < mass m r G H T) :
    markedLoss m r M T G H T ≤ offer m r M T G H*mass m r G H T := by
  rw [← div_le_iff₀ pos,offer,le_min_iff,div_le_iff₀ pos,div_le_iff₀ pos,add_mul,mul_assoc,
    mul_assoc,div_mul_cancel₀ _ pos.ne']
  exact ⟨first_estimate p o,second_estimate p o g pos⟩

theorem Delta_bound (p : Frame m r M T) (o : OnLine (m+1) r G H) (g : Guards m r)
    (pos : 0 < mass m r G H T) :
    xi m r-mass m r G H T*(1/(1-1/(r:ℝ))+offer m r M T G H) ≤
      delta m r M T G H T := by
  rw [delta_eq p,mul_add,mul_one_div]
  linarith only [exterior_cap p o.toPair,offered p o g pos]

theorem mark_slack (p : Frame m r M T) (i : Fin n) (G : Family n) (H : Row n → ℝ) :
    avg (layer (r-1) T) (slack m r T (atMark m r M T G H i)) = markShift m r M T G H i := by
  have h := p.room
  rw [slack_mean _ _ (by omega),atMark,field_mean (by omega)]
  rfl

theorem all_slack (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    avg (layer r T) (slack m r T (off m r M T G H)) =
      shiftAvg m r M T G H-delta m r M T G H T := by
  have h := p.room
  rw [slack_mean _ _ (by omega),delta]
  unfold shiftAvg markShift
  rw [price_div,avg_sub,avg_const (mark_ne p),← markMean,off,field_mean (by omega)]
  ring

#print axioms marked_mean
#print axioms marked_nonneg
#print axioms hit_nonneg
#print axioms ranges
#print axioms offered
#print axioms Delta_bound
#print axioms mark_slack
#print axioms all_slack
end Erdos1020.Slice.Traces.Outer
