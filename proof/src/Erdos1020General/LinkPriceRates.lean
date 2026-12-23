import Erdos1020General.PeakSingleton
import Erdos1020General.RankScale

/-! Free insertion and deletion rates. The parent of an (r−1)-set
has size r−2 and exactly m r possible extensions. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}

def width (m r : ℕ) := 1+xParam m*(1-2*(1/(r:ℝ)))
def lam (m r : ℕ) := (1-2*(1/(r:ℝ)))*gap m r / Sections.R r
def lam₂ (m r : ℕ) := (1-3*(1/(r:ℝ)))*gap2 m r / Sections.R r
def duration (m r : ℕ) := lam m r/(1-lam m r)
def gain (m r : ℕ) := Sections.R r * gap m r/(width m r*(1-xParam m))

theorem r_pos (hr : 3 ≤ r) : 0 < Sections.R r := by
  unfold Sections.R
  exact div_pos (by exact_mod_cast (by omega : 0 < r-1)) (by positivity)

theorem second_pos (hr : 3 ≤ r) : 0 < 1-2*(1/(r:ℝ)) := by
  rw [← mul_div_assoc,mul_one,sub_pos,div_lt_one (by positivity)]
  exact_mod_cast (by omega : 2 < r)

theorem width_ge (m : ℕ) (hr : 3 ≤ r) : 1 ≤ width m r :=
  le_add_of_nonneg_right (mul_nonneg (by unfold xParam; positivity) (second_pos hr).le)

theorem lam_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < lam m r :=
  div_pos (mul_pos (second_pos hr) (Low.gap_positive hm hr)) (r_pos hr)

theorem failure (m : ℕ) (hr : 3 ≤ r) :
    1-lam m r = width m r / ((r:ℝ)-1) := by
  have hr' : (1:ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have rp : (0:ℝ) < r := by positivity
  have h := sub_pos.mpr hr'
  rw [lam,Sections.R,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,gap,width,xParam]
  field_simp
  ring

theorem lam_lt (m : ℕ) (hr : 3 ≤ r) : lam m r < 1 := by
  apply sub_pos.mp
  rw [failure m hr]
  exact div_pos (one_pos.trans_le (width_ge m hr))
    (sub_pos.mpr (by exact_mod_cast (show 1 < r by omega)))

theorem duration_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < duration m r :=
  div_pos (lam_pos hm hr) (sub_pos.mpr (lam_lt m hr))

theorem duration_id (m : ℕ) (hr : 3 ≤ r) :
    (1+duration m r)*lam m r = duration m r := by
  have h := sub_pos.mpr (lam_lt m hr)
  unfold duration
  field_simp
  ring

theorem duration_eq (m : ℕ) (hr : 3 ≤ r) :
    duration m r = ((r:ℝ)-2)*gap m r/width m r := by
  have h : (0:ℝ) < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have p := one_pos.trans_le (width_ge m hr)
  have rp : (0:ℝ) < r := by positivity
  rw [duration,failure m hr,lam,Sections.R,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  field_simp

theorem card_eq (p : Frame m r M T) (a : Fin n) :
    ((ground a).card:ℝ) = (m:ℝ)*r+r-2 := by
  have hr := p.hr
  have h := Nat.mul_le_mul_right r p.hm
  rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,p.ground,Nat.succ_mul,
    Nat.sub_sub,Nat.cast_sub (by omega : 1+1 ≤ m*r+r)]
  push_cast
  ring

theorem shrink_eq (p : Frame m r M T) (a : Fin n) :
    Peak.shrink (ground a).card (r-1) = gap m r := by
  have hr := p.hr
  rw [Peak.shrink,card_eq p,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,(gaps p.hm hr).1]
  congr 1 <;> ring

theorem time_eq (p : Frame m r M T) (a : Fin n) :
    time (ground a).card (r-1) * (1-lam m r) = 1 := by
  have hr := p.hr
  have hm := p.hm
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have b : (0:ℝ) < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have h : (0:ℝ) < ((ground a).card:ℝ) := by
    have := Peak.room p a; exact_mod_cast (by omega : 0 < (ground a).card)
  have d : ((ground a).card:ℝ)+1-((r-1:ℕ):ℝ) = (m:ℝ)*r := by
    rw [card_eq p,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]; ring
  rw [time,d,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,failure m hr,width,xParam]
  field_simp
  rw [card_eq p]
  ring

theorem gain_ge (hm : 2 ≤ m) (hr : 3 ≤ r) : Sections.R r ≤ gain m r := by
  have u := sub_pos.mpr ((x_half hm).trans_lt (by norm_num : (1:ℝ)/2 < 1))
  have w := one_pos.trans_le (width_ge m hr)
  rw [gain,le_div_iff₀ (mul_pos w u)]
  apply mul_le_mul_of_nonneg_left _ (r_pos hr).le
  have c := mul_nonneg (sq_nonneg (xParam m)) (second_pos hr).le
  have y := mul_nonneg (x_pos hm).le (show 0 ≤ 1/(r:ℝ) by positivity)
  change width m r*(1-xParam m) ≤ 1-xParam m*(1/(r:ℝ))
  unfold width
  linarith only [c,y]

#print axioms duration_eq
#print axioms shrink_eq
#print axioms time_eq
#print axioms gain_ge
end Erdos1020.Slice.LinkPrice
