import Erdos1020General.OuterLabel

/-! Multipliers between layers. Comparing two consecutive target ranks accounts for the cost of a random deletion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {s t a b d j : ℕ}

theorem ratio_back (ht : 1 ≤ t) (hj : j ≤ t) :
    Spec.ratio (t-1) t j = 1-(j:ℝ)/t := by
  have law : (t-j)*t.descFactorial j = t*(t-1).descFactorial j := by
    rw [← Nat.descFactorial_succ]
    cases t with
    | zero => omega
    | succ k => simp only [Nat.succ_sub_one,Nat.succ_descFactorial_succ]
  have z : (0:ℝ) < t.descFactorial j := by exact_mod_cast Nat.descFactorial_pos.mpr hj
  have e := congrArg (Nat.cast (R := ℝ)) law
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj] at e
  rw [Spec.ratio]
  field_simp
  linarith only [e]

def cutScale (n t : ℕ) := (t:ℝ)*((n-t+1:ℕ):ℝ)/n

theorem scale_pos (ht : 1 ≤ t) (hs : t ≤ n) : 0 < cutScale n t := by
  have hn : 0 < n := by omega
  unfold cutScale
  positivity

theorem factor_back (ht : 1 ≤ t) (room : 2*t ≤ n) (hj : j ≤ t) (r : ℕ) :
    Slice.factor n r (t-1) j = Slice.factor n r t j *
      ((1-(j:ℝ)/t)*(1-(j:ℝ)/((n-t+1:ℕ):ℝ))) := by
  rw [Slice.factor,Slice.factor,show n-(t-1)=n-t+1 by omega,← ratio_trans r (n-t+1) (show j ≤ n-t by omega),
    ← ratio_trans (t-1) (n-r) hj,ratio_back ht hj]
  rw [show Spec.ratio (n-t) (n-t+1) j = 1-(j:ℝ)/((n-t+1:ℕ):ℝ) from
    ratio_back (by omega : 1 ≤ n-t+1) (by omega : j ≤ n-t+1)]
  ring

theorem factor_nn (n r t d : ℕ) : 0 ≤ Slice.factor n r t d :=
  mul_nonneg (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)

theorem cut_factor (ht : 1 ≤ t) (room : 2*t ≤ n) (hj : 1 ≤ j) (r : ℕ) :
    cutScale n t*(Slice.factor n r t j-Slice.factor n r (t-1) j) ≤ (j:ℝ)*Slice.factor n r t j := by
  by_cases le : j ≤ t
  · rw [factor_back ht room le]
    have hn : 0 < n := by omega
    have hu : 0 < (n:ℝ)-t+1 := by
      have l : (t:ℝ) ≤ n := by exact_mod_cast (show t ≤ n by omega)
      linarith only [l]
    have q : (1:ℝ) ≤ j := by exact_mod_cast hj
    have z := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (j:ℝ)) (sub_nonneg.mpr q)) (factor_nn n r t j)
    rw [cutScale,Nat.cast_add,Nat.cast_one,Nat.cast_sub (show t ≤ n by omega)]
    field_simp
    linarith only [z]
  have u : Slice.factor n r t j = 0 := by
    simp [Slice.factor,Spec.ratio,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp le)]
  rw [u,mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (scale_pos ht (by omega)).le
    (sub_nonpos.mpr (factor_nn _ _ _ _))

theorem ratio_falls (hb : a ≤ b) (j : ℕ) :
    Spec.ratio a b (j+1) ≤ Spec.ratio a b 1*Spec.ratio a b j := by
  rw [ratio_step]
  apply mul_le_mul_of_nonneg_right _ (ratio_nonneg _ _ _)
  by_cases e : j < a
  · have x : 0 < b := by omega
    have u : (0:ℝ) < ((b-j:ℕ):ℝ) := by exact_mod_cast (show 0 < b-j by omega)
    rw [ratio_one,div_le_div_iff₀ u (by positivity),Nat.cast_sub e.le,Nat.cast_sub (e.le.trans hb)]
    linarith only [mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ b by exact_mod_cast hb)
      (by positivity : (0:ℝ) ≤ j)]
  rw [Nat.sub_eq_zero_of_le (not_lt.mp e),Nat.cast_zero,zero_div]
  exact ratio_nonneg _ _ _

theorem factor_falls (room : r+t ≤ n) (j : ℕ) :
    Slice.factor n r t (j+1) ≤ Slice.factor n r t 1*Slice.factor n r t j := by
  rw [Slice.factor,Slice.factor,Slice.factor,mul_mul_mul_comm (Spec.ratio r (n-t) 1)]
  exact mul_le_mul (ratio_falls (by omega) _) (ratio_falls (by omega) _) (ratio_nonneg _ _ _)
    (mul_nonneg (ratio_nonneg _ _ _) (ratio_nonneg _ _ _))

theorem degree_drop (room : r+t ≤ n) (hd : 1 ≤ d) (hj : d ≤ j) (z : Slice.factor n r t 1 ≤ 1/2) :
    (j:ℝ)*Slice.factor n r t j ≤ (d:ℝ)*Slice.factor n r t d := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rw [Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_left (factor_falls room j) (by positivity)) ?_
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (factor_nn _ _ _ _)) ih
    linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (j:ℝ)+1),
      show (1:ℝ) ≤ j by exact_mod_cast (hd.trans hj)]

#print axioms ratio_back
#print axioms cut_factor
#print axioms ratio_falls
#print axioms factor_falls
#print axioms degree_drop
end Erdos1020.Slice.Traces.Outer
