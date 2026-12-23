import Erdos1020General.OuterCondition

/-! The last mark supplies a lower bound for all centred mark shifts.
Use conditional expectations before recovering the exterior coefficients. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i j : Fin n} {q : ℕ} {e : Fin q ↪ Fin n}

def R (r : ℕ) := 1-1/(r:ℝ)
def lambda (m r : ℕ) := 1/(1-xParam m/R r)

def labelVal (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (j : Fin n) :=
  inflation T.card r * (link r (markMean m r M T G H) T j-markMean m r M T G H T) /
    (R r*delta m r M T G H T)

def offset (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (i : Fin n) :=
  (markShift m r M T G H i-shiftAvg m r M T G H)/delta m r M T G H T

theorem Rpos (hr : 3 ≤ r) : 0 < R r := by rw [R];linarith only [denom hr]

theorem Rgap (hm : 2 ≤ m) (hr : 3 ≤ r) : xParam m < R r := by
  have x : xParam m ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  rw [R]
  linarith only [x,denom hr]

theorem inflate (p : Frame m r M T) : inflation T.card r ≤ lambda m r := by
  have hm := p.hm
  have hr := p.hr
  have t := p.room
  have size : (T.card:ℝ) = ((m:ℝ)+1)*(r-1) := by
    rw [p.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  have z : 0 < (T.card:ℝ)-r := sub_pos.mpr (by exact_mod_cast (show r < T.card by omega))
  have g : 0 < 1-xParam m/R r := sub_pos.mpr ((div_lt_one (Rpos hr)).mpr (Rgap hm hr))
  rw [inflation,lambda,div_le_div_iff₀ z g,size,R,xParam]
  have vr : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have w : 0 ≤ (r:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ r by omega))
  field_simp
  linarith only [mul_nonneg (show (0:ℝ) ≤ m by positivity) vr.le,
    mul_nonneg (show (0:ℝ) ≤ r by positivity) w]

theorem shift_diff (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    markMean m r M T G H T-atMark m r M T G H i T =
      xParam m*(markShift m r M T G H i-shiftAvg m r M T G H) := by
  have z := x_pos p.hm
  unfold markShift shiftAvg
  unfold markShift
  rw [price_div,avg_sub,avg_const (mark_ne p),← markMean]
  field_simp
  ring

theorem charge_rate (p : Frame m r M T) :
    ((T.card:ℝ)-((r-1:ℕ):ℝ))/r*xParam m = R r := by
  have hm := p.hm
  have hr := p.hr
  rw [p.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,xParam,R]
  field_simp
  ring

theorem limit_link (p : Frame m r M T) (o : Pair (m+1) r G H) (l : Last M i) (hj : j ∈ T) :
    link r (markMean m r M T G H) T j-markMean m r M T G H T ≤
    R r*delta m r M T G H T+(R r-xParam m)*(markShift m r M T G H i-shiftAvg m r M T G H) := by
  have hr := p.hr
  have h : link r (markMean m r M T G H) T j ≤ link r (atMark m r M T G H i) T j := by
    refine avg_mono fun Y hy => ?_
    have a := mem_powersetCard.mp hy
    refine order_average p o l (insert_subset hj (a.1.trans (erase_subset _ _))) ?_
    have no : j ∉ Y := fun v => notMem_erase j _ (a.1 v)
    rw [card_insert_of_notMem no,a.2]
    omega
  have b := link_charge p o l.mem hj
  have u : off m r M T G H T-atMark m r M T G H i T =
      xParam m*(delta m r M T G H T+(markShift m r M T G H i-shiftAvg m r M T G H)) := by
    rw [mul_add,← shift_diff p,delta,mul_div_cancel₀ _ (x_pos p.hm).ne']
    ring
  dsimp only at b
  rw [u,← mul_assoc,charge_rate p] at b
  linarith only [b,h,shift_diff p G H i]

theorem order_point {a s Q R x F : ℝ} (q0 : 0 < Q) (p : 0 < R) (u : x < R)
    (e : F ≤ 1/(1-x/R)) (a0 : 0 ≤ a) (h : a ≤ R*Q+(R-x)*s) :
    F*a/(R*Q)-1/(1-x/R) ≤ s/Q := by
  have g : 0 < 1-x/R := sub_pos.mpr ((div_lt_one p).mpr u)
  have f : 0 < R-x := sub_pos.mpr u
  apply le_trans (sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e a0)
    (mul_pos p q0).le) (le_refl (1/(1-x/R)))) _
  rw [show 1/(1-x/R) = R/(R-x) by field_simp]
  field_simp
  linarith only [h]

theorem label_order (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ M)
    (hj : j ∈ T) (pos : 0 < delta m r M T G H T) (z : 0 ≤ labelVal m r M T G H j) :
    labelVal m r M T G H j-lambda m r ≤ offset m r M T G H i := by
  obtain ⟨l,hl⟩ := has_last (show 1 ≤ M.card by rw [p.size]; exact le_trans (by decide) p.hm)
  have hr := p.hr
  have ht := p.room
  have b := inflation_pos (by omega : 1 ≤ r) (by omega : r < T.card)
  have w := mul_pos (Rpos hr) pos
  rw [labelVal,le_div_iff₀ w,zero_mul] at z
  exact order_point pos (Rpos hr) (Rgap p.hm hr) (inflate p)
    (nonneg_of_mul_nonneg_right z b) ((limit_link p o hl hj).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub (order_shift p o hl hi) le_rfl)
        (sub_pos.mpr (Rgap p.hm hr)).le)))

#print axioms Rgap
#print axioms inflate
#print axioms shift_diff
#print axioms charge_rate
#print axioms limit_link
#print axioms order_point
#print axioms label_order
end Erdos1020.Slice.Traces.Outer
