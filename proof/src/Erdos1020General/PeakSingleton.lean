import Erdos1020General.PeakParent

/-! A centered coordinate sum is fixed by the normalized deletion difference. A uniform bound holds separately at every parent. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {S Y : Row n} {t : ℕ} {u : Fin n → ℝ} {a : Fin n}

def shrink (P t : ℕ) := ((P:ℝ)-t)/(P+1-(t:ℝ))

theorem parent_lin (ht : 1 ≤ t) (h : t < S.card) (hy : Y ∈ layer (t-1) S)
    (z : lin u S = 0) :
    parent t S (lin u) Y = shrink S.card t * lin u Y := by
  have ne : (S \ Y).Nonempty := card_pos.mp (by rw [extend_size ht h.le hy]; omega)
  have e : lin u (S \ Y) + lin u Y = 0 := (sum_sdiff (mem_powersetCard.mp hy).1).trans z
  have q (j) (hj : j ∈ S \ Y) : lin u (insert j Y) = u j + lin u Y :=
    sum_insert (mem_sdiff.mp hj).2
  rw [parent_eq ht h.le hy,avg_congr q,avg_add,avg_const ne]
  have l : avg (S \ Y) u = -lin u Y / (S.card+1-(t:ℝ)) := by
    change lin u (S \ Y) / ((S \ Y).card:ℝ) = _
    rw [eq_neg_of_add_eq_zero_left e,extend_size ht h.le hy,Nat.cast_add,
      Nat.cast_one,Nat.cast_sub h.le]
    ring
  have b : (t:ℝ) < S.card := by exact_mod_cast h
  have p : (0:ℝ) < S.card+1-(t:ℝ) := by linarith
  rw [l,shrink]
  field_simp
  ring

theorem grad_lin (ht : 1 ≤ t) (h : t < S.card) (hx : X ∈ layer t S)
    (z : lin u S = 0) : grad t S (lin u) X = lin u X := by
  have sz := (mem_powersetCard.mp hx).2
  have b : (t:ℝ) < S.card := by exact_mod_cast h
  have p : (0:ℝ) < S.card+1-(t:ℝ) := by linarith
  have a : (0:ℝ) < t := by exact_mod_cast ht
  have c := a.trans b
  have e (Y) (hy : Y ∈ layer (t-1) X) :
      parent t S (lin u) Y = shrink S.card t * lin u Y := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
    exact parent_lin ht h (mem_powersetCard.mpr ⟨sub.trans (mem_powersetCard.mp hx).1,sz⟩) z
  rw [grad,stay,K_compl h.le _ _ hx,avg_congr e,avg_mul_left,restricted_lin u
    (by rw [sz]; omega),sz,Nat.cast_sub ht,Nat.cast_one,shrink,time]
  field_simp
  ring

theorem lin_cap (ht : 1 ≤ t) (h : t < S.card) (hy : Y ∈ layer (t-1) S)
    (z : lin u S = 0) :
    time S.card t * condCov S Y (lin u) (lin u) ≤
      inflation S.card t * dot (layer t S) (lin u) (lin u) := by
  have hs := extend_size ht h.le hy
  have ne : (S \ Y).Nonempty := card_pos.mp (by omega)
  have e : condCov S Y (lin u) (lin u) = pairCov (S \ Y) u u := by
    apply (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0))
    rw [condCov,← pair_double ne,← pair_double ne]
    apply avg_congr
    intro i hi
    apply avg_congr
    intro j hj
    have I : lin u (insert i Y) = u i + lin u Y := sum_insert (mem_sdiff.mp hi).2
    have J : lin u (insert j Y) = u j + lin u Y := sum_insert (mem_sdiff.mp hj).2
    rw [I,J]
    ring
  have b : (t:ℝ) < S.card := by exact_mod_cast h
  have p : (0:ℝ) < S.card+1-(t:ℝ) := by linarith
  have a : (0:ℝ) < t := by exact_mod_cast ht
  have c := a.trans b
  have d : (1:ℝ) < S.card := by exact_mod_cast (by omega : 1 < S.card)
  have f : (0:ℝ) < S.card-t := by linarith
  have g : (0:ℝ) < S.card-1 := by linarith
  have k : pairCov (S \ Y) u u ≤ (∑ i ∈ S, u i ^ 2) / ((S \ Y).card:ℝ) := by
    rw [pairCov]
    apply (sub_le_self _ (mul_self_nonneg _)).trans
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp_rw [← sq]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)
  rw [e,lin_var ht h z]
  apply (mul_le_mul_of_nonneg_left k (time_pos ht h.le).le).trans_eq
  rw [hs,Nat.cast_add,Nat.cast_one,Nat.cast_sub h.le,
    show (S.card:ℝ)-t+1 = S.card+1-(t:ℝ) by ring,inflation,kap,time]
  field_simp

#print axioms parent_lin
#print axioms grad_lin
#print axioms lin_cap
end Erdos1020.Slice.Traces.Peak
