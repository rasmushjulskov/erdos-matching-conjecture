import Erdos1020General.OuterAverage

/-! A common count weight puts the two off-row laws on the same
denominator. Their difference in the upper singleton coefficient is zero. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {s j : ℕ}

def broad (m r s j : ℕ) :=
  ((m.choose j:ℝ)*(m*(r-1)).choose (s-j))/(m*r-1).choose s

def shift (m r s : ℕ) (T : Row n) (j : ℕ) :=
  (chance s m (T.card-r) j-chance s (m-1) (T.card-r+1) j)/xParam m

theorem broad_nn (m r s j : ℕ) : 0 ≤ broad m r s j := by unfold broad; positivity

theorem law_off (p : Frame m r M T) (hs : s ≤ r) (hj : j ≤ s) :
    chance s m (T.card-r) j =
      (1-((s:ℝ)-j)/((m:ℝ)*(r-1)))*broad m r s j := by
  have t := p.room
  have e := p.after.2
  rw [p.size] at e
  rw [chance,broad,e,reduce_pop (by omega : s-j ≤ T.card-r+1),p.after_real,
    p.after.1,Nat.cast_sub hj]
  ring

theorem shrink (hm : 1 ≤ m) (hj : j ≤ m) :
    ((m-1).choose j:ℝ) = (1-(j:ℝ)/m)*m.choose j := by
  have a := reduce_pop (q := m-1) (s := j) (by omega)
  rw [Nat.sub_add_cancel hm,Nat.cast_sub hm,Nat.cast_one,sub_add_cancel] at a
  exact a

theorem law_mark (p : Frame m r M T) (hj : j ≤ m) (s : ℕ) :
    chance s (m-1) (T.card-r+1) j = (1-(j:ℝ)/m)*broad m r s j := by
  have h := p.after.2
  have hm := p.hm
  have u := p.size
  rw [chance,broad,show m-1+(T.card-r+1)=m*r-1 by omega,p.after.1,shrink (by omega) hj]
  ring

theorem shift_eq (p : Frame m r M T) (hs : s ≤ r) (hj : j ≤ min s m) :
    shift m r s T j = (((r:ℝ)*j-s)/(r-1))*broad m r s j := by
  have hm := p.hm
  have hr := p.hr
  have a : (0:ℝ) < r-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [shift,law_off p hs (by omega),law_mark p (by omega),xParam]
  field_simp
  ring

theorem shift_nn (p : Frame m r M T) (hs : s ≤ r) (hj : j ∈ Icc 1 (min s m)) :
    0 ≤ shift m r s T j := by
  have hr := p.hr
  obtain ⟨l,u⟩ := mem_Icc.mp hj
  rw [shift_eq p hs u]
  apply mul_nonneg _ (broad_nn _ _ _ _)
  apply div_nonneg
  · have t : (s:ℝ) ≤ r := by exact_mod_cast hs
    exact sub_nonneg.mpr (t.trans (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast l)))
  exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ r by omega))

theorem upper_zero (p : Frame m r M T) : shift m r r T 1 = 0 := by
  have hm := p.hm
  have hr := p.hr
  rw [shift_eq p le_rfl (by omega)]
  simp

def firstLow (m r : ℕ) :=
  lowerFail m r/(((r:ℝ)-1)-((r:ℝ)-2)*xParam m)

theorem lower_one (p : Frame m r M T) : shift m r (r-1) T 1 = firstLow m r := by
  have hm := p.hm
  have hr := p.hr
  have ht := p.room
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b : 0 < (m:ℝ)*(r-1)-(r-1)+1 := by
    have d : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    linarith only [le_mul_of_one_le_left a.le d]
  have z : ((m*(r-1)).choose (r-1-1):ℝ)*((m:ℝ)*(r-1)-(r-1)+1) =
      ((m*(r-1)).choose (r-1):ℝ)*((r:ℝ)-1) := by
    have u := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq (m*(r-1)) (r-1-1))
    have l : r-1-1 ≤ m*(r-1) := by rw [← p.after.1]; omega
    rw [show r-1-1+1 = r-1 by omega,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub l,
      Nat.cast_mul,Nat.cast_sub (show 1 ≤ r-1 by omega),
      Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one] at u
    linarith only [u]
  have y := p.before.2
  rw [p.after.1] at y
  have v : ((m*(r-1)).choose (r-1-1):ℝ) =
      ((m*(r-1)).choose (r-1):ℝ)*((r:ℝ)-1)/((m:ℝ)*(r-1)-(r-1)+1) :=
    (eq_div_iff b.ne').mpr z
  rw [shift_eq p (Nat.sub_le _ _) (by omega),broad,Nat.choose_one_right,v,
    Nat.cast_one,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,firstLow,← y,xParam]
  have e : (r:ℝ)-1-(r-2)*(1/(m:ℝ)) = ((m:ℝ)*(r-1)-(r-1)+1)/m := by
    field_simp
    ring
  rw [e]
  field_simp
  ring

#print axioms law_off
#print axioms law_mark
#print axioms shift_eq
#print axioms shift_nn
#print axioms upper_zero
#print axioms lower_one
end Erdos1020.Slice.Traces.Outer
