import Erdos1020General.LinkPriceRetain
import Erdos1020General.LinkPriceTail
import Erdos1020General.RankScale

/-! The two last-row lower estimates. Both use the ordinary off-row
constraint. Taking the positive part before averaging still permits
ordered correlation. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces.Low
variable {z J : ℝ}

def loss (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (z : ℝ) :=
  dot (layer (r-1-1) (ground a)) (part a H) (fun X => max 0 (z-part a (slack m r G H) X))

theorem den_cancel (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    den n m r * (gap m r / lowWeight (m+1) r) = 1/(m:ℝ) := by
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have d := rate_pos (by omega : 2 ≤ r) (off_size hm (by omega) pop).2.1
  have e : 1/(m:ℝ)/rate n r = gap m r := inverse_rate hm (by omega) pop
  rw [den,← e]
  field_simp

theorem lf_floor (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (a : Fin n) (ls : LSStatement m r) (p : Pair (m+1) r G H)
    (hz : z ≤ gap m r/lowWeight (m+1) r*(upWeight m r-offMean r a H)) :
    lastMean r a H*z ≤ LF m r a G H := by
  have hh : 0 ≤ lastMean r a H :=
    div_nonneg (sum_nonneg fun _ _ => (p.range _).1) (Nat.cast_nonneg _)
  have hr' : 2 ≤ r := by omega
  apply (mul_le_mul_iff_right₀ (den_pos hm hr' pop)).mp
  rw [lf_den hm hr' pop]
  apply le_trans _ (last_pay a hm hr' pop ls p)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hh)
    (den_pos hm hr' pop).le)
  rw [mul_left_comm (lastMean _ _ _),← mul_assoc,den_cancel hm hr pop]
  apply mul_le_mul_of_nonneg_left _ (x_pos hm).le
  linarith only [c01_le a hr' (off_size hm hr' pop).2.2 p]

theorem through_point (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (a : Fin n) (ls : LSStatement m r) (p : Pair (m+1) r G H)
    {Y : Row n} (h : 0 < part a H Y) :
    gap m r/lowWeight (m+1) r*(upWeight m r-K (r-1) (ground a) H Y) ≤
      part a (slack m r G H) Y := by
  have hr' : 2 ≤ r := by omega
  apply (mul_le_mul_iff_right₀ (den_pos hm hr' pop)).mp
  rw [← mul_assoc,den_cancel hm hr pop,part,value_eq hm hr' pop]
  have s := through_lower hm hr' pop ls p (Y := insert a Y) h
  rw [extension (p.off_size_lower hm hr' pop h).2,K_erase] at s
  exact s

theorem short_factor (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) (a : Fin n) :
    Slice.factor (ground a).card (r-1) (r-1-1) 1 * gap m r =
      xParam m^2 * ((1-2*(1/(r:ℝ))) * Sections.R r) := by
  have h := sizes a hm hr pop
  have big := Nat.mul_le_mul_right r hm
  have q : (ground a).card-(r-1-1) = m*r := by omega
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have vp : (0:ℝ) < (m:ℝ)*r-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m*r by omega))
  rw [Slice.factor,q,h.2.2,ratio_one,ratio_one,Nat.cast_sub (by omega : 1 ≤ m*r),
    Nat.cast_mul,Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ r-1),Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,Sections.R_eq hr,gap,xParam]
  rw [show 1-1/(m:ℝ)*(1/(r:ℝ)) = ((m:ℝ)*r-1)/(m*r:ℝ) by field_simp]
  have vp' : 0 < (r:ℝ)*m-1 := by rw [mul_comm]; exact vp
  field_simp
  ring

theorem charge_part {d b x t k s : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hb : 0 < b)
    (hx : 0 ≤ x) (hj : 0 ≤ J) (e : t*d = x^2*k) (h : k ≤ (4*b*J)^2)
    (v : 16*s^2 ≤ t) : d/b*s ≤ x*J := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  have y : (d*s)^2 ≤ (x*J*b)^2 := by
    have q := (mul_le_mul_of_nonneg_right v hd.le).trans (e.le.trans
      (mul_le_mul_of_nonneg_left h (sq_nonneg _)))
    linarith only [q,mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hd.le hd') (sq_nonneg s)]
  exact le_of_sq_le_sq y (by positivity)

theorem shortfall (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (a : Fin n) (ls : LSStatement m r) (p : Pair (m+1) r G H)
    (hz : z ≤ gap m r/lowWeight (m+1) r*(upWeight m r-offMean r a H))
    (hj : 0 ≤ J) (root : (1-2*(1/(r:ℝ)))*Sections.R r ≤ (4*lowWeight (m+1) r*J)^2) :
    loss m r a G H z ≤ xParam m*lastMean r a H*J := by
  have d := gap_positive hm hr
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have r₀ := (sizes a hm hr pop).1
  have hf : Left univ H := fun _ _ _ _ lt _ _ => p.dec.compare lt
  have hx : Left (ground a) (part a H) :=
    hf.insertFirst (subset_univ _) (mem_univ _) (notMem_erase _ _)
  have h := bounded_part (by omega : 1 ≤ r-1)
    (by omega : r-1-1+(r-1) ≤ (ground a).card) p.dec hx (fun X _ => p.range X)
  have hh : 0 ≤ lastMean r a H :=
    div_nonneg (sum_nonneg fun _ _ => (p.range _).1) (Nat.cast_nonneg _)
  have c := charge_part d (by unfold gap; exact sub_le_self _ (by positivity))
    b (x_pos hm).le hj (short_factor hm hr pop a) root h.2
  have hh' := mul_le_mul_of_nonneg_left c hh
  rw [mul_left_comm (lastMean _ _ _),mul_left_comm (lastMean _ _ _) (xParam m),
    ← mul_assoc (xParam m)] at hh'
  apply le_trans _ ((mul_le_mul_of_nonneg_left h.1 (div_pos d b).le).trans hh')
  unfold loss dot
  rw [← avg_mul_left]
  refine avg_mono fun Y _ => ?_
  rw [mul_left_comm (gap m r / _)]
  rcases (p.range (insert a Y)).1.eq_or_lt with h|h
  · simp only [part,← h,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ h.le
  apply max_le (by positivity)
  have l := through_point hm hr pop a ls p (Y := Y) h
  have j := mul_le_mul_of_nonneg_left (le_max_right 0
    (K (r-1) (ground a) H Y-offMean r a H)) (div_pos d b).le
  unfold offMean at j hz
  linarith only [l,j,hz]

#print axioms lf_floor
#print axioms short_factor
#print axioms shortfall
end Erdos1020.Slice.LinkPrice
