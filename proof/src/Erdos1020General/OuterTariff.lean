import Erdos1020General.OuterTotal

/-! Sum the variance costs and identify exactly the portion paid on
singleton rows. Keep both quantities for the split estimate. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def singleCost (s m q : ℕ) := massLaw s m q 1 * cost m 1

def fullCost (m r : ℕ) (T : Row n) :=
  price m r*rawCost r m (T.card-r+1)+rawCost (r-1) m (T.card-r+1)

def firstCost (m r : ℕ) (T : Row n) :=
  price m r*singleCost r m (T.card-r+1)+singleCost (r-1) m (T.card-r+1)

def totalCap (m r : ℕ) :=
  1/(1-xParam m)*(price m r/(1-xParam m)+(1-1/(r:ℝ))/(1-xParam m*(1-1/(r:ℝ))))

def oneCap (m r : ℕ) :=
  ((1-lowerFail m r)/(1-1/(r:ℝ))+lowerFail m r/(1+(xParam m/(1-xParam m))/((r:ℝ)-1)))/
    (1-xParam m)^2

theorem raw_sum (p : Frame m r M T) : fullCost m r T ≤ totalCap m r := by
  have hm := p.hm
  have hr := p.hr
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (m:ℝ)*r-r := by
    linarith only [mul_pos a (show 0 < (r:ℝ) by positivity)]
  have c : 0 < (m:ℝ)*r-(r-1) := by linarith only [b]
  have s := cost_total p le_rfl (by omega)
  have t := cost_total p (Nat.sub_le r 1) (by omega)
  refine (add_le_add (mul_le_mul_of_nonneg_left s (price_pos hm (by omega)).le) t).trans_eq ?_
  rw [totalCap,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,xParam]
  have e : 1-1/(m:ℝ) = ((m:ℝ)-1)/m := by field_simp
  have z : 1-1/(m:ℝ)*(1-1/(r:ℝ)) = ((m:ℝ)*r-(r-1))/(m*(r:ℝ)) := by field_simp
  rw [e,z]
  field_simp

theorem first_laws (p : Frame m r M T) :
    massLaw r m (T.card-r+1) 1 = lowerFail m r ∧
    massLaw (r-1) m (T.card-r+1) 1 = lowerFail m r/(1+(xParam m/(1-xParam m))/((r:ℝ)-1)) := by
  have hm := p.hm
  have hr := p.hr
  have ht := p.room
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have e : 1-1/(m:ℝ) = ((m:ℝ)-1)/m := by field_simp
  have z : 1+(1/(m:ℝ)/((m-1)/m))/((r:ℝ)-1) =
      (((m:ℝ)-1)*(r-1)+1)/((m-1)*(r-1)) := by field_simp
  unfold massLaw
  rw [singleton_ratio (by omega) (by omega),singleton_ratio (by omega) (by omega),
    (avoids p).1,(avoids p).2,fail_eq hm (by omega),Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_add,Nat.cast_one,p.after_real,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,xParam,e,z]
  rw [show (m:ℝ)*(r-1)-r+1 = (m-1)*(r-1) by ring,
      show (m:ℝ)*(r-1)-(r-1)+1 = (m-1)*(r-1)+1 by ring]
  constructor <;> field_simp

theorem first_sum (p : Frame m r M T) : firstCost m r T = oneCap m r := by
  have hm := p.hm
  have hr := p.hr
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < 1-1/(r:ℝ) := by linarith only [denom hr]
  have c : price m r*lowerFail m r = (1-lowerFail m r)/(1-1/(r:ℝ)) := by
    have e := price_eq hm (by omega : 2 ≤ r)
    rw [fail_eq hm (by omega)] at e
    rw [eq_div_iff b.ne']
    linarith only [e]
  have d : cost m 1 = 1/(1-xParam m)^2 := by
    rw [cost,xParam,Nat.cast_one,show 1-1/(m:ℝ) = ((m:ℝ)-1)/m by field_simp]
    field_simp
  rw [firstCost,singleCost,singleCost,(first_laws p).1,(first_laws p).2,d,← mul_assoc,c,oneCap]
  ring

theorem split_points {s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (q : ℕ) (u v : ℝ) :
    points s m q (splitRate u v) =
      singleCost s m q/u + (rawCost s m q-singleCost s m q)/v := by
  rw [points,rawCost,split_weight hs hm,split_weight hs hm,singleCost,splitRate,ite_eq_left rfl,
    add_sub_cancel_left]
  congr 1
  rw [weight,weight,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have h := (mem_Icc.mp hj).1
  rw [splitRate,ite_eq_right (by omega : j ≠ 1)]

theorem tariff_bound (p : Frame m r M T) (u v : ℝ) (hv : 0 < v) :
    tariff m r T (splitRate u v) ≤ oneCap m r/u+(totalCap m r-oneCap m r)/v := by
  have hm := p.hm
  have hr := p.hr
  apply le_trans _ (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (raw_sum p) (le_refl (oneCap m r))) hv.le))
  rw [tariff,split_points (by omega) (by omega),split_points (by omega) (by omega),
    ← first_sum p,firstCost,fullCost]
  exact le_of_eq (by ring)

#print axioms raw_sum
#print axioms first_laws
#print axioms first_sum
#print axioms split_points
#print axioms tariff_bound
end Erdos1020.Slice.Traces.Outer
