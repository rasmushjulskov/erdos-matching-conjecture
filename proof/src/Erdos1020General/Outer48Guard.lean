import Erdos1020General.OuterGate

/-! Compare the exterior mass with its score coordinates from 48 marks onward. Every rank from 3 and every upper bound on the score are allowed. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.From48
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

theorem distance (hm : 48 ≤ m) (hr : 3 ≤ r) :
    lowWeight m (r-1)-lowerFail (m+1) r ≤ 1/3000*(1-lowWeight m (r-1)) := by
  have c := lower_cap (by omega : 15 ≤ m+1) hr
  have b := lower_cap (by omega : 15 ≤ m) hr
  have f := beta_le (by omega : 4 ≤ m) hr
  have e : (48:ℝ) ≤ m := by exact_mod_cast hm
  have bound : 1/(2*(m:ℝ)*(m-1)-1) ≤ 1/4500 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [sq_nonneg ((m:ℝ)-48),e]
  have z := (ratio_le (by omega : 2 ≤ m) hr).trans bound
  rw [sub_le_iff_le_add,div_le_iff₀ (lower_pos (by omega) (by omega))] at z
  linarith only [c,b,f,z]

theorem compare (p : Frame m r M T) (o : Pair (m+1) r G H) (hm : 48 ≤ m) {c : ℝ}
    (bound : Score m (r-1) (avg (layer r T) (ind G)) (avg (layer (r-1) T) H) ≤ c) :
    mass m r G H T ≤ 3001/3000*c := by
  have hr := p.hr
  have t := p.room
  have u := p.lower_mean o
  have z := distance hm hr
  have g := mul_le_mul_of_nonneg_right z (sub_nonneg.mpr u)
  have f := (avg_range (S := layer (r-1) T) fun X _ => o.range X).1
  rw [gain_mean (by omega)]
  rw [Score,upWeight] at bound
  linarith only [g,f,bound]

#print axioms distance
#print axioms compare
end Erdos1020.Slice.Traces.Outer.Test.From48
