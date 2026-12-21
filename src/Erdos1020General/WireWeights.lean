import Erdos1020General.WireSource

/-! Recover the eight failure probabilities and both selector increments from the four weights. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

def avoidAt (s b : ℝ) := b*(s-1)/(s-1+b)
def failAt (s b : ℝ) := s*b/(s-1+b)

theorem avoidAt_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    failure k r = avoidAt r (lowWeight k r) := by
  have h := Weights.normalized hk hr
  have p := low_pos hk hr
  have q := failure_pos hk hr
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  unfold avoidAt
  field_simp at h ⊢
  linarith only [h]

theorem failAt_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    lowerFail k r = failAt r (lowWeight k r) := by
  have h := fail_eq hk hr
  rw [avoidAt_eq hk hr,avoidAt] at h
  have p := low_pos hk hr
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  unfold failAt
  apply mul_left_cancel₀ a.ne'
  field_simp at h ⊢
  linarith only [h]

theorem omit_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    eMin (m+1) r = failAt r (lowWeight (m+1) r) - avoidAt r (lowWeight (m+1) r) := by
  have k : 2 ≤ m+1 := by omega
  have s : 2 ≤ r := by omega
  rw [← failure_ratio k s,← avoidAt_eq k s,← failAt_eq k s,lowerFail]

def Vars.jump (s : Vars) :=
  let d := avoidAt (s.r-1) s.bt
  d + d*(s.r-1)/(s.m*(s.r-2))

def Vars.linkJump (s : Vars) :=
  let d := failAt (s.r-1) s.bt
  d + d*(s.r-2)/(s.m*(s.r-2)+1)

theorem jump_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    newUpper m (r-1) = (source m r).jump := by
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have h := upper_price_jump hm t
  have a : 0 < (r:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < r by omega))
  have b : 0 < (r:ℝ)-1 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,show 1-1/((r:ℝ)-1) =
    ((r:ℝ)-2)/((r:ℝ)-1) by field_simp; ring] at h
  simp only [Vars.jump,source]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ r),← avoidAt_eq k t,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  field_simp at h ⊢
  linarith only [h]

theorem linkJump_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    newLower m (r-1) = (source m r).linkJump := by
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have h := lower_price_jump hm t
  have a : 0 < (r:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < r by omega))
  have b : 0 < (r:ℝ)-1 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,xParam,
    show 1-1/((r:ℝ)-1)+1/(m:ℝ)*(1/(r-1)) =
      (m*(r-2)+1)/((m:ℝ)*(r-1)) by field_simp; ring] at h
  simp only [Vars.linkJump,source]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ r),← failAt_eq k t,Nat.cast_one]
  field_simp at h ⊢
  linarith only [h]

def Vars.singleton (s : Vars) :=
  s.m*(s.r-1)/(s.m*(s.r-1)+1) * failAt s.r s.b

theorem single_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    feeLow m r = (source m r).singleton := by
  rw [feeLow,failAt_eq (by omega) (by omega)]
  rfl

#print axioms avoidAt_eq
#print axioms failAt_eq
#print axioms omit_eq
#print axioms jump_eq
#print axioms linkJump_eq
#print axioms single_eq
end Erdos1020.Slice.Traces.Moments.Wire
