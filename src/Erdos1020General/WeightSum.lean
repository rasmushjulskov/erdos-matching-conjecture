import Erdos1020General.WeightThird

/-! A rational tangent inequality for the product over marks. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}

theorem prod_sum (n : ℕ) (g : ℕ → ℝ) (p : ∀ i < n, 0 ≤ g i) :
    1 + ∑ i ∈ range n, g i ≤ ∏ i ∈ range n, (1+g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => p i (by omega))
    have h := p n (by omega)
    rw [prod_range_succ,sum_range_succ]
    have hn : 0 ≤ ∑ i ∈ range n, g i :=
      sum_nonneg fun i hi => p i (Nat.lt_succ_of_lt (mem_range.mp hi))
    linarith only [mul_le_mul_of_nonneg_right prev (add_nonneg zero_le_one h),mul_nonneg hn h]

theorem sum_index (m : ℕ) :
    ∑ i ∈ range m, (i:ℝ) = (m:ℝ)*(m-1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

def adjust (m r i : ℕ) := ((i:ℝ)+1) / (((m:ℝ)+1)*(m*r-(i+1)))

def power (m : ℕ) := (1+1/(m:ℝ))^m

theorem denom (hm : 1 ≤ m) (hr : 2 ≤ r) (hi : i < m) :
    0 < (m:ℝ)*r-(i+1) := by
  have a : 2*m ≤ m*r := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m hr
  exact sub_pos.mpr (by exact_mod_cast (show i+1 < m*r by omega))

theorem factor (hm : 1 ≤ m) (hr : 2 ≤ r) (hi : i < m) :
    ratioM m r i = (1+1/(m:ℝ)) * (1+adjust m r i) := by
  have a := denom hm hr hi
  rw [ratioM,adjust]
  field_simp
  ring

theorem tangent (hm : 1 ≤ m) (hr : 2 ≤ r) (hi : i < m) :
    (4*(r:ℝ)*((i:ℝ)+1)-m) / ((m:ℝ)*(m+1)*(2*r-1)^2) ≤ adjust m r i := by
  have a := denom hm hr hi
  have b : 0 < 2*(r:ℝ)-1 := by linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  rw [adjust]
  have z : 0 ≤ (r:ℝ) * ((m:ℝ)-2*((i:ℝ)+1))^2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (mul_pos (by positivity) a)]
  linarith only [mul_nonneg (by positivity : 0 ≤ (m:ℝ)+1) z]

theorem sum_adjust (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/(2*(r:ℝ)-1) ≤ ∑ i ∈ range m, adjust m r i := by
  have b : 0 < 2*(r:ℝ)-1 := by linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  refine le_trans ?_ (sum_le_sum fun i hi => tangent hm hr (mem_range.mp hi))
  rw [← sum_div,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_index]
  simp only [sum_const,card_range,nsmul_eq_mul]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem lower_inv (hm : 1 ≤ m) (hr : 2 ≤ r) :
    power m * (1+1/(2*(r:ℝ)-1)) ≤ 1/failure (m+1) r := by
  have h := prod_sum m (adjust m r) (fun i hi =>
    div_nonneg (by positivity) (mul_pos (by positivity) (denom hm hr hi)).le)
  have f : (∏ i ∈ range m, ratioM m r i) =
      power m * ∏ i ∈ range m, (1+adjust m r i) := calc
    _ = ∏ i ∈ range m, ((1+1/(m:ℝ)) * (1+adjust m r i)) :=
      prod_congr rfl fun i hi => factor hm hr (mem_range.mp hi)
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range,power]
  rw [by_marks hm hr,f]
  exact mul_le_mul_of_nonneg_left ((add_le_add_right (sum_adjust hm hr) _).trans h)
    (by unfold power; positivity)

#print axioms prod_sum
#print axioms lower_inv
end Erdos1020.Slice.Weights
