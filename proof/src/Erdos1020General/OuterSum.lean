import Erdos1020General.OuterWeight

/-! The difference of probabilities is nonnegative on positive counts.
Its total on each layer is the same lower failure probability. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {s : ℕ}

theorem avoids (p : Frame m r M T) :
    avoid r (m-1) (T.card-r+1) = failure m r ∧
    avoid (r-1) (m-1) (T.card-r+1) = lowerFail m r := by
  obtain ⟨i,hi⟩ := mark_ne p
  have t := one_avoid p hi
  rwa [card_erase_of_mem hi,p.size] at t

theorem rate_top (p : Frame m r M T) :
    weight 1 r m (shift m r r T) = lowerFail m r := by
  have hr := p.hr
  have e := p.fresh.1
  rw [p.size] at e
  rw [shift_total p le_rfl,(avoids p).1,e,fail_eq p.hm (by omega),
    div_eq_iff (x_pos p.hm).ne']
  ring

theorem rate_low (p : Frame m r M T) :
    weight 1 (r-1) m (shift m r (r-1) T) = lowerFail m r := by
  have e := p.fresh.2
  rw [p.size] at e
  rw [shift_total p (Nat.sub_le _ _),(avoids p).2,e,div_eq_iff (x_pos p.hm).ne']
  ring

theorem paid_shift (p : Frame m r M T) (s : ℕ) (f : Row n → ℝ) (X : Row n) :
    paid 1 s M f X (shift m r s T) =
      (loss s (T.card-r) M f X-lost s (T.card-r+1) M f X)/xParam m := by
  unfold paid shift lost loss
  rw [mean_hits,hits,p.size]
  simp only [div_mul_eq_mul_div,sub_mul]
  rw [← sum_div,sum_sub_distrib]

theorem draw_diff (p : Frame m r M T) (h : s ≤ r) (f : Row n → ℝ) (X : Row n) :
    (draw s (T.card-r) M f X-(avg M fun i => draw s (T.card-r+1) (M.erase i) f X))/xParam m =
      weight 1 s m (shift m r s T)*(1-avg (layer s X) f)-paid 1 s M f X (shift m r s T) := by
  rw [shift_total p h,paid_shift p]
  have e (i : Fin n) (hi : i ∈ M) : draw s (T.card-r+1) (M.erase i) f X =
      1-avoid s (m-1) (T.card-r+1)+avoid s (m-1) (T.card-r+1)*avg (layer s X) f -
        loss s (T.card-r+1) (M.erase i) f X := by
    rw [draw,card_erase_of_mem hi,p.size]
  rw [avg_congr e,avg_sub,avg_const (mark_ne p),draw,p.size,lost]
  ring

def xi (m r : ℕ) := (price m r+1)*lowerFail m r

def exteriorHit (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  lowerFail m r*(price m r*avg (layer r X) (ind G)+avg (layer (r-1) X) H)

def markedLoss (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  price m r*paid 1 r M (ind G) X (shift m r r T)+
    paid 1 (r-1) M H X (shift m r (r-1) T)

def delta (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (off m r M T G H X-markMean m r M T G H X)/xParam m

theorem delta_eq (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (X : Row n) :
    delta m r M T G H X = xi m r-exteriorHit m r G H X-markedLoss m r M T G H X := by
  have a := draw_diff p le_rfl (ind G) X
  have b := draw_diff p (Nat.sub_le r 1) H X
  rw [rate_top p] at a
  rw [rate_low p] at b
  rw [delta,off,markMean,xi,exteriorHit,markedLoss]
  unfold field atMark
  simp only [field,avg_add,avg_mul_left]
  linear_combination price m r * a + b

theorem delta_mean (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    avg (layer r T) (delta m r M T G H) = delta m r M T G H T := by
  have ht := p.room
  have tr : r ≤ T.card := by omega
  unfold delta markMean off atMark
  rw [price_div,avg_sub,field_mean tr,avg_swap]
  simp only [field_mean tr]

theorem xi_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    xi m r = 1+(1-lowerFail m r)/((r:ℝ)-1) := by
  have a := price_eq hm (by omega : 2 ≤ r)
  have t : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [fail_eq hm (by omega)] at a
  rw [xi]
  field_simp at a ⊢
  linarith only [a]

theorem exterior_cap (p : Frame m r M T) (o : Pair (m+1) r G H) :
    exteriorHit m r G H T ≤ mass m r G H T/(1-1/(r:ℝ)) := by
  have hr := p.hr
  have t := price_eq p.hm (by omega : 2 ≤ r)
  rw [fail_eq p.hm (by omega)] at t
  rw [le_div_iff₀ (by linarith only [denom hr] : 0 < 1-1/(r:ℝ)),exteriorHit]
  apply le_trans _ (W_cap p o)
  have s := (avg_range (S := layer (r-1) T) fun X _ => o.range X).1
  rw [W]
  linarith only [congrArg (· * avg (layer r T) (ind G)) t,
    mul_nonneg (mul_nonneg (lower_pos p.hm (by omega : 2 ≤ r)).le
      (show 0 ≤ 1/(r:ℝ) by positivity)) s]

#print axioms rate_top
#print axioms rate_low
#print axioms paid_shift
#print axioms draw_diff
#print axioms delta_eq
#print axioms delta_mean
#print axioms xi_eq
#print axioms exterior_cap
end Erdos1020.Slice.Traces.Outer
