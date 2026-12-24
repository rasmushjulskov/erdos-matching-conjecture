import Erdos1020General.OuterBudget

/-! The first moment of the broad count distribution bounds the
entire variance cost. An omitted last term at j=m can only help. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {s j q : ℕ}

theorem count_sum (hs : 1 ≤ s) (hm : 1 ≤ m) (q : ℕ) :
    (∑ j ∈ Icc 1 (min s m), m.choose j*j*q.choose (s-j)) ≤
      m*(m-1+q).choose (s-1) := by
  let I := (antidiagonal (s-1)).filter (fun t => t.1 ≤ m-1)
  have e : (∑ j ∈ Icc 1 (min s m), m.choose j*j*q.choose (s-j)) =
      ∑ y ∈ I, m*((m-1).choose y.1*q.choose y.2) := by
    refine sum_bij (fun i _ => (i-1,s-i)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [I,mem_filter,mem_antidiagonal]
      have h := mem_Icc.mp hi
      omega
    · intro i hi j hj e
      have u := mem_Icc.mp hi
      have v := mem_Icc.mp hj
      simp only [Prod.mk.injEq] at e
      omega
    · rintro ⟨i,j⟩ h
      simp only [I,mem_filter,mem_antidiagonal] at h
      exact ⟨i+1,mem_Icc.mpr (by omega),by simp; omega⟩
    · intro i hi
      have z := Nat.choose_mul (n := m) (mem_Icc.mp hi).1
      rw [Nat.choose_one_right,Nat.choose_one_right] at z
      rw [z,mul_assoc]
  rw [e,← mul_sum,Nat.add_choose_eq]
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))

theorem broad_sum (p : Frame m r M T) (hs : s ≤ r) (s1 : 1 ≤ s) :
    (∑ j ∈ Icc 1 (min s m), broad m r s j*j) ≤
      (m:ℝ)*s/(m*(r:ℝ)-s) := by
  have hr := p.hr
  have hm := p.hm
  have ht := p.room
  have e := p.after
  have id : m-1+m*(r-1) = m*r-1 := by rw [← e.1]; have := p.size; omega
  have u := count_sum s1 (show 1 ≤ m by omega) (m*(r-1))
  rw [id] at u
  have d : s ≤ m*r-1 := by omega
  have b : (0:ℝ) < (m*r-1).choose s := by exact_mod_cast Nat.choose_pos d
  have c : 0 < (m:ℝ)*r-s := sub_pos.mpr (by exact_mod_cast (show s < m*r by omega))
  have a : ((m*r-1).choose s:ℝ)*s = (m*r-1).choose (s-1)*((m:ℝ)*r-s) := by
    have z := congrArg (fun v : ℕ => (v:ℝ)) (Nat.choose_succ_right_eq (m*r-1) (s-1))
    rw [Nat.sub_add_cancel s1,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : s-1 ≤ m*r-1),
      Nat.cast_sub s1,Nat.cast_sub (by omega : 1 ≤ m*r),Nat.cast_mul,Nat.cast_one] at z
    linarith only [z]
  unfold broad
  simp_rw [div_mul_eq_mul_div,mul_right_comm (m.choose _:ℝ) (↑((m*(r-1)).choose _)) _]
  rw [← sum_div]
  have z : (∑ j ∈ Icc 1 (min s m), (m.choose j:ℝ)*j*(m*(r-1)).choose (s-j)) ≤
        (m:ℝ)*(m*r-1).choose (s-1) := by exact_mod_cast u
  apply (div_le_div_of_nonneg_right z b.le).trans
  rw [div_le_div_iff₀ b c]
  linarith only [congrArg ((m:ℝ)* ·) a]

theorem cost_term (p : Frame m r M T) (hj : j ≤ m) (s : ℕ) :
    massLaw s m (T.card-r+1) j*cost m j ≤
      (m:ℝ)/(m-1)*(broad m r s j*j) := by
  have hm := p.hm
  have a : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  rcases hj.eq_or_lt with h|e
  · subst j
    have w := broad_nn m r s m
    rw [cost,sub_self,mul_zero,div_zero,mul_zero]
    exact mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr a.le))
      (mul_nonneg w (by positivity))
  · have u : (0:ℝ) < m-j := sub_pos.mpr (by exact_mod_cast e)
    have v := sub_pos.mpr a
    rw [massLaw,law_mark p e.le,cost]
    apply le_of_eq
    field_simp

def rawCost (s m q : ℕ) :=
  weight 1 s m (fun j => massLaw s m q j*cost m j)

theorem cost_total (p : Frame m r M T) (hs : s ≤ r) (s1 : 1 ≤ s) :
    rawCost s m (T.card-r+1) ≤ (m:ℝ)/(m-1)*(m*s/(m*(r:ℝ)-s)) := by
  have hm := p.hm
  have a : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left (broad_sum p hs s1)
    (div_nonneg (by positivity) (sub_nonneg.mpr a.le)))
  rw [mul_sum]
  exact sum_le_sum fun j hj => cost_term p ((mem_Icc.mp hj).2.trans (min_le_right _ _)) s

#print axioms count_sum
#print axioms broad_sum
#print axioms cost_term
#print axioms cost_total
end Erdos1020.Slice.Traces.Outer
