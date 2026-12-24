import Erdos1020General.OuterSwap

/-! Conditioning a disjoint test on one label just deletes that label
from the sampling population. Compare the point links before projecting. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i j : Fin n} {s : ℕ}

theorem point_K (hj : j ∈ T) (hs : 1 ≤ s) (room : s+r ≤ T.card) (f : Row n → ℝ) :
    link s (K r T f) T j = avg (layer r (T.erase j)) f := by
  have t : s-1+r ≤ (T.erase j).card := by rw [card_erase_of_mem hj]; omega
  rw [link,← avg_disj_marginal _ _ _ t]
  refine avg_congr fun Y _ => ?_
  have e : T \ insert j Y = T.erase j \ Y := by ext a; simp [and_assoc,and_left_comm]
  rw [K,e]

theorem local_point (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ M) (hj : j ∈ T) :
    avg (layer r T) (atMark m r M T G H i) ≤
      (((r-1:ℕ):ℝ)/T.card)*avg (layer r (T.erase j)) (atMark m r M T G H i)+
      (1-((r-1:ℕ):ℝ)/T.card)*avg (layer r (T.erase j)) (off m r M T G H) := by
  have hr := p.hr
  have ht := p.room
  have w : ((r-1:ℕ):ℝ)/T.card ≤ 1 :=
    (div_le_one (by have z : 1 ≤ T.card := by omega
                    positivity)).mpr (by exact_mod_cast (show r-1 ≤ T.card by omega))
  let f := atMark m r M T G H i
  have e : avg (layer (r-1) T) (K r T f) = avg (layer r T) f :=
    avg_disj_marginal _ _ _ (by omega) _
  rw [← e,condition hj (by omega),point_K hj (by omega) (by omega),
    ← point_K (s := r) hj (by omega) (by omega) (off m r M T G H)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (avg_mono fun Y hy => row_order p o hi hj hy) (sub_nonneg.mpr w))

theorem conditional_shift {a b c A B C z v : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) (v1 : v ≤ 1)
    (h : a=z*b+(1-z)*c) (k : A=z*B+(1-z)*C)
    (ord : b ≤ B) (left : a ≤ v*c+(1-v)*C) :
    z*(b-a) ≤ (1-v)*(A-a) := by
  have top : (1-z)*(C-c) ≤ A-a := by
    linarith only [h,k,mul_le_mul_of_nonneg_left ord z0]
  have e : z*(b-a) = (1-z)*(a-c) := by linarith only [h]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left top (sub_nonneg.mpr v1),
    mul_le_mul_of_nonneg_left left (sub_nonneg.mpr z1)]

theorem link_charge (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ M) (hj : j ∈ T) :
    let f := atMark m r M T G H i
    link r f T j-f T ≤ ((T.card:ℝ)-((r-1:ℕ):ℝ))/r*(off m r M T G H T-f T) := by
  intro f
  have hr := p.hr
  have ht := p.room
  have z : (0:ℝ) < T.card := by exact_mod_cast (show 0 < T.card by omega)
  have w : (0:ℝ) < r := by positivity
  have ord : link r f T j ≤ link r (off m r M T G H) T j := by
    refine avg_mono fun Y hy => ?_
    have h := mem_powersetCard.mp hy
    refine mark_le p o hi (insert_subset hj (h.1.trans (erase_subset _ _))) ?_
    have nj : j ∉ Y := fun v => notMem_erase j _ (h.1 v)
    rw [card_insert_of_notMem nj,h.2]
    omega
  have a := condition hj (by omega : 1 ≤ r) f
  have b := condition hj (by omega : 1 ≤ r) (off m r M T G H)
  have e := conditional_shift (by positivity)
    ((div_le_one z).mpr (by exact_mod_cast (show r ≤ T.card by omega)))
    ((div_le_one z).mpr (by exact_mod_cast (show r-1 ≤ T.card by omega)))
    a b ord (local_point p o hi hj)
  unfold f at *
  unfold atMark off at *
  rw [field_mean (by omega),field_mean (by omega)] at e
  field_simp at e ⊢
  linarith only [e]

#print axioms point_K
#print axioms local_point
#print axioms conditional_shift
#print axioms link_charge
end Erdos1020.Slice.Traces.Outer
