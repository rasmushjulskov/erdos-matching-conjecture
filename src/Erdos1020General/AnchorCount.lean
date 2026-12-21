import Erdos1020General.MarkSquare

/-! First-order data for the number of marks. A count is linear,
even though its two indicator functions are not. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {i j : Fin n}

def number (M : Row n) (X : Row n) := (countMark M X : ℝ)
def mask (M : Row n) (d : ℕ) (X : Row n) : ℝ := if countMark M X = d then 1 else 0

theorem number_lin (M : Row n) : number M = lin (fun i => atLabel i M) := by
  ext X
  rw [number,countMark,inter_comm,← countMark,← count_indicator]
  rfl

theorem number_mean (hn : r ≤ n) (M : Row n) :
    mean r (number M) = (M.card:ℝ)*r/n := by
  rw [number_lin,linear_mean hn,lin,count_indicator,countMark,univ_inter]
  ring

theorem number_cov (hr : 1 ≤ r) (hn : r < n) (M : Row n) (f : Row n → ℝ) :
    cov r f (number M) = kap n r * ∑ i ∈ M, coeff r f i := by
  rw [cov,number_lin,arbitrary_linear hr hn,linear_mean hn.le]
  simp only [atLabel,ite_mul,zero_mul,one_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  ring

theorem scalar_gram (hr : 1 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    linearGram r f g = kap n r * ∑ i, coeff r f i*coeff r g i := by
  have room : r < Fintype.card (Fin n) := by simpa
  unfold linearGram linPart ip dot space
  rw [avg_mul_lin_sum r (lin (coeff r f))]
  simp_rw [avg_lin_coord hr room (sum_coeff r f),Fintype.card_fin,mul_left_comm _ (kap _ _),
    ← mul_sum,mul_comm (coeff r g _) (coeff r f _)]

theorem absent_pair {X : Row n} (hx : X ∈ layer (r-1) (univ \ {i,j})) : i ∉ X ∧ j ∉ X := by
  have h := (mem_powersetCard.mp hx).1
  exact ⟨fun a => (mem_sdiff.mp (h a)).2 (by simp),fun a => (mem_sdiff.mp (h a)).2 (by simp)⟩

theorem number_diff (hr : 1 ≤ r) (hn : r < n) (M : Row n) (i j : Fin n) :
    coeff r (number M) i - coeff r (number M) j = atLabel i M - atLabel j M := by
  by_cases eq : i = j
  · rw [eq,sub_self,sub_self]
  have v : (layer (r-1) (univ \ {i,j})).Nonempty := powersetCard_nonempty.mpr (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair eq]; omega)
  rw [coeff_sub_eq_delta hr (by simpa : r < Fintype.card (Fin n)),delta,
    ← avg_const v (atLabel i M-atLabel j M)]
  refine avg_congr fun X hx => ?_
  rw [number_lin,lin,lin,sum_insert (absent_pair hx).1,sum_insert (absent_pair hx).2,
    add_sub_add_right_eq_sub]

theorem number_coeff (hr : 1 ≤ r) (hn : r < n) (M : Row n) (i : Fin n) :
    coeff r (number M) i = atLabel i M - (M.card:ℝ)/n := by
  have t := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun j (_ : j ∈ univ) => number_diff hr hn M i j)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    sum_coeff,sub_zero,count_indicator,countMark,univ_inter] at t
  have pos : 0 < n := by omega
  field_simp
  linarith only [t]

theorem number_gram (hr : 1 ≤ r) (hn : r < n) (M : Row n) (f : Row n → ℝ) :
    linearGram r (number M) f = cov r f (number M) := by
  rw [scalar_gram hr hn,number_cov hr hn]
  simp only [number_coeff hr hn,sub_mul,sum_sub_distrib,← mul_sum,sum_coeff,mul_zero,
    sub_zero,atLabel,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem number_variance (hr : 1 ≤ r) (hn : r < n) (M : Row n) :
    cov r (number M) (number M) = kap n r*M.card*(1-(M.card:ℝ)/n) := by
  rw [number_cov hr hn]
  have eq (i) (hi : i ∈ M) : coeff r (number M) i = 1-(M.card:ℝ)/n := by
    simp [number_coeff hr hn,atLabel,hi]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_assoc]

#print axioms number_mean
#print axioms number_cov
#print axioms scalar_gram
#print axioms number_gram
#print axioms number_variance
end Erdos1020.Slice.Traces
