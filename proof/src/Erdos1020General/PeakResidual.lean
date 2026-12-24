import Erdos1020General.PeakWindow
import Erdos1020General.RankNoise

/-! The same deletion variance bounds the disjoint field and its correlation with the residual. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def spread (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  (1-excess r G H)*(excess r G H-saved m r H)

def jump (r : ℕ) (G : Family n) (H : Row n → ℝ) := D r (gapField r G H)

theorem shift_square (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    cov r (gapField r G H) (gapField r G H) ≤ spread m r G H := by
  have hr := p.hr
  rw [V_square (by omega) p.within.le o.toPair,spread,saved]
  linarith only [defect_lower p.hm hr p.ground o]

theorem spread_pos (p : Frame m r M T) (o : OnLine (m+1) r G H) : 0 ≤ spread m r G H := by
  apply le_trans _ (shift_square p o)
  rw [← centered_square p.within.le]
  unfold avg
  positivity

theorem jump_square (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    ip r (jump r G H) (jump r G H) ≤ spread m r G H := by
  have hr := p.hr
  have q := p.room_all
  have z := (projected_fin hr q (gapField r G H)).square_bound (hi_le_lo hr (by omega))
  have a := (linear_size (by omega) p.within (gapField r G H)).2
  have e := pow_le_one₀ (lo_nonneg ..)
    ((lo_bound p.hm hr p.ground).trans ((x_half p.hm).trans (by norm_num))) (n := 2)
  apply le_trans _ (shift_square p o)
  unfold jump
  linarith only [z,mul_le_of_le_one_left (sub_nonneg.mpr a) e]

theorem centered_pair {F J : Row n → ℝ} (t : r ≤ n) (h : mean r J = 0) :
    ip r F J ^ 2 ≤ cov r F F * ip r J J := by
  let L := fun X => F X - mean r F
  have e : ip r L J = ip r F J := by
    have z : avg (space r (Fin n)) J = 0 := h
    simp only [ip,dot,L,sub_mul,avg_sub,avg_mul_left,z,mul_zero,sub_zero]
  have z : ip r L L = cov r F F := by
    rw [← centered_square t]
    simp only [ip,dot,L,sq]
  rw [← z,← e]
  exact Exterior.ip_cauchy _ _ _

theorem cross_bound (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    ip r (gapField r G H) (tail m r G H) ≤ xParam m*risk m r G H := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (x_pos p.hm).le (Real.sqrt_nonneg _))
  have h := (centered_pair (F := gapField r G H) p.within.le (Low.residual_mean p G H)).trans
    (mul_le_mul (shift_square p o) (Low.residual_bound p G H) (nonneg ..) (spread_pos p o))
  change _ ≤ (xParam m*Real.sqrt (spread m r G H*higherLoss m r G H))^2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (spread_pos p o) (cost_pos p G H))]
  exact h.trans_eq (mul_left_comm _ _ _)

#print axioms jump_square
#print axioms cross_bound
end Erdos1020.Slice.Traces.Peak
