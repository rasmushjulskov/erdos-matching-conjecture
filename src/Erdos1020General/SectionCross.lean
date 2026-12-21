import Erdos1020General.SectionLower

/-! Express the two disjoint correlations in the same normalization
as the mixed moment, and bound the mean on the last section. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

theorem joint_lower (a : Fin n) (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (H : Row n → ℝ) :
    factor k r * ip r (nested (r-1) H) (K r univ (nested (r-1) H)) =
      (1-1/(k:ℝ)*R r)*c00 r a H + 2*(1/(k:ℝ)*R r)*c01 r a H := by
  have room := (off_size hk hr pop).2.2
  have all : insert a (ground a) = univ := insert_erase (mem_univ _)
  have size : ((ground a).card:ℝ)+1 = n := by
    exact_mod_cast (by rw [ground, card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]; omega : (ground a).card+1 = n)
  have h := joint_section (show a ∉ ground a from notMem_erase _ _) H
    (by omega : 1 ≤ r-1) (Nat.sub_le r 1) (by rw [all,card_univ,Fintype.card_fin]; omega)
  dsimp only at h
  rw [all,size] at h
  rw [ip,space,h]
  unfold c00 c01
  generalize hp : ((r-1:ℕ):ℝ)/(n:ℝ) = p
  have s := share hk hr pop
  rw [hp] at s
  rw [mul_add,← mul_assoc,← mul_assoc]
  have e : factor k r * (1-2*p) = 1 - 1/(k:ℝ)*R r := by
    rw [mul_sub,mul_one,mul_left_comm,s,factor]; ring
  rw [e,mul_left_comm (factor k r) 2,s]

theorem last_le (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ha : Final a) (p : Pair (k+1) r G H) :
    0 ≤ lastMean r a H ∧ lastMean r a H ≤ mean (r-1) H ∧
      mean (r-1) H ≤ offMean r a H := by
  have cap := sub_room a (off_size hk hr pop).2.2
  have le : lastMean r a H ≤ offMean r a H := by
    unfold lastMean
    rw [← avg_inc_marginal (by omega : r-1 ≤ (ground a).card) (Nat.sub_le _ 1)]
    exact avg_mono fun Y hy => (lifted ha hr p hy).2
  have eq := split_avg a hk hr pop H
  have ps : 0 ≤ 1/(k:ℝ)*R r := by unfold R; positivity
  have pos : 0 < factor k r := add_pos_of_pos_of_nonneg one_pos ps
  refine ⟨div_nonneg (sum_nonneg fun X _ => (p.range _).1) (Nat.cast_nonneg _),?_,?_⟩
  · apply (mul_le_mul_iff_right₀ pos).mp
    unfold factor at eq ⊢
    linarith only [eq,le]
  · apply (mul_le_mul_iff_right₀ pos).mp
    unfold factor at eq ⊢
    linarith only [eq,mul_le_mul_of_nonneg_left le ps]

#print axioms joint_lower
#print axioms last_le
end Erdos1020.Slice.Ordered.Sections
