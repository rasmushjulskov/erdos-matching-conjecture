import Erdos1020General.TraceCost

/-! Uniform numerical constants on the exterior population. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n}

theorem inv15 (hm : 15 ≤ m) : xParam m ≤ 1/15 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)

theorem fee_range (hm : 15 ≤ m) (hr : 3 ≤ r) :
    0 ≤ fee m r ∧ fee m r ≤ 1/10 := by
  have t := denom hr
  have a : 0 < 1-1/(r:ℝ) := by linarith only [t]
  have z := lower_cap hm hr
  have l := lower_pos (by omega : 2 ≤ m) (by omega : 2 ≤ r)
  have x := (x_pos (by omega : 2 ≤ m)).le
  have b : 0 ≤ 1/(r:ℝ)*lowerFail m r := by positivity
  have g : 0 ≤ 1-1/(r:ℝ)*lowerFail m r :=
    sub_nonneg.mpr ((mul_le_of_le_one_left l.le (by linarith only [a])).trans (by linarith only [z]))
  have q : (1-1/(r:ℝ)*lowerFail m r)/(1-1/(r:ℝ)) ≤ 3/2 :=
    (div_le_iff₀ a).mpr (by linarith only [t,b])
  exact ⟨mul_nonneg x (div_nonneg g a.le),
    (mul_le_mul (inv15 hm) q (div_nonneg g a.le) (by norm_num)).trans (by norm_num)⟩

theorem adj_cap (hm : 15 ≤ m) (hr : 3 ≤ r) :
    adj m r ≤ 107/100 ∧ adj m r ≤ keep m r + fee m r*50/27 := by
  have p := lower_drop (show 2 ≤ m by omega) (show 2 ≤ r by omega)
  have a := lower_cap hm hr
  have e : 54/100 ≤ 1-lowerFail (m+1) r := by linarith only [p,a]
  have pe : 0 < 1-lowerFail (m+1) r := by linarith only [e]
  have t := adj_eq (show 2 ≤ m by omega) (show 2 ≤ r by omega)
  rw [eOff] at t
  constructor
  · apply le_of_mul_le_mul_right _ pe
    have d := mul_le_mul (inv15 hm) a (lower_pos (by omega) (by omega)).le (by norm_num)
    linarith only [t,p,d,e]
  apply le_of_mul_le_mul_right _ pe
  linarith only [adj_diff (show 2 ≤ m by omega) hr,mul_le_mul_of_nonneg_left e (fee_range hm hr).1]

theorem Frame.large (p : Frame m r M T) (hm : 15 ≤ m) : 16*(r-1) ≤ T.card := by
  rw [p.pop]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Frame.fee_eq (p : Frame m r M T) :
    fee m r = rate T.card r * ((1-xParam m/((r:ℝ)-1))*(1-lowerFail m r/r)) := by
  have h := p.hm
  have t := p.hr
  have q := p.room
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have v : 0 < ((T.card-r:ℕ):ℝ) := by exact_mod_cast (show 0 < T.card-r by omega)
  have e := p.after_real
  have d : 0 < (m:ℝ)*(r-1)-1 := by linarith only [v,e]
  rw [fee,xParam,rate,show ((T.card-r:ℕ):ℝ) = (m:ℝ)*(r-1)-1 by linarith only [e]]
  field_simp

theorem Frame.fee_lower (p : Frame m r M T) (hm : 15 ≤ m) :
    rate T.card r*((1-1/(15*((r:ℝ)-1)))*(1-23/(50*(r:ℝ)))) ≤ fee m r := by
  have t := p.hr
  have rp : (3:ℝ) ≤ r := by exact_mod_cast t
  have g : 0 < (r:ℝ)-1 := by linarith
  have u := sub_le_sub_left (div_le_div_of_nonneg_right (inv15 hm) g.le) 1
  have a := sub_le_sub_left (div_le_div_of_nonneg_right (lower_cap hm t)
    (Nat.cast_nonneg (α := ℝ) r)) 1
  rw [div_div] at u a
  rw [p.fee_eq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_) (by unfold rate; positivity)
  · exact u
  · exact a
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  exact sub_nonneg.mpr ((div_le_iff₀ g).mpr (by linarith only [rp,inv15 hm]))

#print axioms fee_range
#print axioms adj_cap
#print axioms Frame.fee_lower
end Erdos1020.Slice.Traces
