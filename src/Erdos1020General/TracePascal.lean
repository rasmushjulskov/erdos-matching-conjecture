import Erdos1020General.TraceExclusion

/-! Convexity of the hypergeometric probability as a function of the
number of accepted marks, up to the last nonzero value. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {q k j m a : ℕ}

theorem secant {g : ℕ → ℝ} (slope : ∀ i j, i ≤ j → g (i+1)-g i ≤ g (j+1)-g j)
    (h : a ≤ m) : (m:ℝ)*(g a - g 0) ≤ a*(g m - g 0) := by
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have u : g a - g 0 ≤ a*(g (b+1)-g b) := by
      have t := sum_le_sum (s := range a) fun i hi =>
        slope i b ((mem_range.mp hi).le.trans hb)
      rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul] at t
      exact t
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih,u]

theorem pascal (h : a ≤ m) (room : m ≤ q) (j : ℕ) :
    (m:ℝ)*((q-a).choose j:ℝ) ≤
      (m-a:ℝ)*q.choose j + (a:ℝ)*(q-m).choose j := by
  let g := fun i : ℕ => ((q-m+i).choose j:ℝ)
  have slope : ∀ i l, i ≤ l → g (i+1)-g i ≤ g (l+1)-g l := by
    intro i l il
    unfold g
    cases j with
    | zero => simp
    | succ j =>
      rw [← Nat.add_assoc,← Nat.add_assoc,Nat.choose_succ_succ,Nat.choose_succ_succ
        (q-m+l) j,Nat.cast_add,Nat.cast_add,add_sub_cancel_right,add_sub_cancel_right]
      exact_mod_cast Nat.choose_le_choose j (Nat.add_le_add_left il _)
  have t := secant slope (Nat.sub_le m a)
  unfold g at t
  rw [Nat.sub_add_cancel room,Nat.add_zero,show q-m+(m-a)=q-a by omega,
    Nat.cast_sub h] at t
  linarith only [t]

def endpoint (q j m : ℕ) := ((q-m).choose j:ℝ)/q.choose j

theorem response_eq (ha : a < k) (room : a+j ≤ q) :
    response q k j a = endpoint q j a := by
  rw [response,ite_eq_right ha.ne,endpoint,← inv_inj,inv_div,inv_div]
  exact (Weights.exchange room).symm

theorem response_bounds (a k j q : ℕ) :
    0 ≤ response q k j a ∧ response q k j a ≤ 1 := by
  rw [response]
  split
  · norm_num
  have t : ((q-j).choose a:ℝ) ≤ q.choose a := by
    exact_mod_cast Nat.choose_le_choose a (Nat.sub_le q j)
  exact ⟨by positivity,div_le_one_of_le₀ t (by positivity)⟩

theorem response_line (ha : a ≤ m) (room : m+j ≤ q) (lt : m < k) :
    (m:ℝ)*response q k j a ≤ m-a+(a:ℝ)*endpoint q j m := by
  have pos : (0:ℝ) < q.choose j := by exact_mod_cast Nat.choose_pos (show j ≤ q by omega)
  rw [response_eq (ha.trans_lt lt) (by omega),endpoint,endpoint]
  field_simp
  linarith only [pascal ha (by omega : m ≤ q) j]

theorem endpoint_lower (hk : 2 ≤ k) (ht : 2 ≤ j) :
    endpoint (k*j-1) (j-1) (k-1) = lowerFail k j := by rw [lower_eq hk ht,endpoint]

#print axioms response_line
#print axioms response_bounds
end Erdos1020.Slice.Traces
