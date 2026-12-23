import Erdos1020General.MomentSetup
import Erdos1020General.TraceClose

/-! The two count prices need both positive denominators. Compare the
exterior mass with its coordinates on the original score line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

structure Guards (m r : ℕ) : Prop where
  first : 0 < 1-2*lowerFail (m+1) r
  second : 0 < 1-(1+(1-1/(r:ℝ)))*lowerFail (m+1) r

theorem guards (hm : 15 ≤ m) (hr : 3 ≤ r) : Guards m r := by
  have cap := lower_cap (show 15 ≤ m+1 by omega) hr
  have p := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  constructor
  · linarith only [cap]
  · linarith only [cap,mul_nonneg (by positivity : 0 ≤ 1/(r:ℝ)) p.le]

theorem beta_le (hm : 4 ≤ m) (hr : 3 ≤ r) : lowWeight m (r-1) ≤ lowerFail m r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact (Weights.upper_limit (by omega) (by omega)).trans (lower_limit (by omega) (by omega))

theorem ratio_le (hm : 2 ≤ m) (hr : 3 ≤ r) :
    lowerFail m r/lowerFail (m+1) r-1 ≤ 1/(2*(m:ℝ)*(m-1)-1) := by
  have h := Weights.ratio_high hm (by omega : 2 ≤ r)
  rw [fail_eq hm (by omega),fail_eq (by omega) (by omega),
    mul_div_mul_left _ _ (by have a : (3:ℝ) ≤ r := by exact_mod_cast hr
                             have b : 1/(r:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
                             exact (sub_pos.mpr b).ne')] at h
  exact h

theorem distance (hm : 96 ≤ m) (hr : 3 ≤ r) :
    lowWeight m (r-1)-lowerFail (m+1) r ≤ 1/13000*(1-lowWeight m (r-1)) := by
  have c := lower_cap (by omega : 15 ≤ m+1) hr
  have b := lower_cap (by omega : 15 ≤ m) hr
  have f := beta_le (by omega : 4 ≤ m) hr
  have e : (96:ℝ) ≤ m := by exact_mod_cast hm
  have bound : 1/(2*(m:ℝ)*(m-1)-1) ≤ 1/18000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [sq_nonneg ((m:ℝ)-96),e]
  have z := (ratio_le (by omega : 2 ≤ m) hr).trans bound
  rw [sub_le_iff_le_add,div_le_iff₀ (lower_pos (by omega) (by omega))] at z
  linarith only [c,b,f,z]

theorem compare (p : Frame m r M T) (o : Pair (m+1) r G H) (hm : 96 ≤ m)
    (bound : Score m (r-1) (avg (layer r T) (ind G)) (avg (layer (r-1) T) H) ≤ 13/50) :
    mass m r G H T ≤ 13001/50000 := by
  have hr := p.hr
  have t := p.room
  have u := p.lower_mean o
  have z := distance hm hr
  have g := mul_le_mul_of_nonneg_right z (sub_nonneg.mpr u)
  have f := (avg_range (S := layer (r-1) T) fun X _ => o.range X).1
  rw [gain_mean (by omega)]
  rw [Score,upWeight] at bound
  linarith only [g,f,bound]

#print axioms guards
#print axioms beta_le
#print axioms ratio_le
#print axioms distance
#print axioms compare
end Erdos1020.Slice.Traces.Outer
