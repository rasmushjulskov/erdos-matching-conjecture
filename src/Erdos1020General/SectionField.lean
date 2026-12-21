import Erdos1020General.SectionBalance
import Erdos1020General.SectionRates

/-! The corrected blend off the last label. Its lower estimate retains
part of the useful positive slack on the last link. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def corrected (k r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  upperTest k r G H X + rate n r * upWeight k r * nested (r-1) (delta a G H) X

def paidField (k r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  upWeight k r - K r (ground a) (corrected k r a G H) Y

def keep (n k r : ℕ) := 1-rate n r*upWeight k r/lowWeight k r

theorem keep_nonneg (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) : 0 ≤ keep n k r := by
  have b := low_pos hk hr
  have le : 1/(k:ℝ) ≤ lowWeight k r := point_share hk hr
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have size := (off_size hk hr pop).1
  have nr : (0:ℝ) < (n-r:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt (off_size hk hr pop).2.1
  have e : ((n-r:ℕ):ℝ) = (k:ℝ)*r-1 := by
    rw [size,Nat.cast_sub (by nlinarith : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one]
  rw [keep,sub_nonneg,div_le_one b,rate,div_mul_eq_mul_div,div_le_iff₀ nr,upWeight,e]
  have h := (div_le_iff₀ kp).mp le
  have rp : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left rp b.le]

theorem corrected_value (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (a : Fin n) (G : Family n) (H : Row n → ℝ) (h : Y ∈ layer (r-1) (ground a)) :
    paidField k r a G H Y = value k r G H (insert a Y) -
      rate n r * upWeight k r * K (r-1) (ground a) (delta a G H) Y := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have room : r ≤ (ground a \ Y).card := by
    have := (off_size hk hr pop).2.2
    rw [card_sdiff_of_subset sub,sz,ground,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]; omega
  rw [paidField,value,K_erase,← K_nested room (delta a G H)]
  unfold K corrected
  rw [avg_add,avg_mul_left,sub_add_eq_sub_sub]

theorem hold {A B D U : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (h : B*D ≤ U) :
    (1-A/B)*U ≤ U-A*D := by
  have l := mul_le_mul_of_nonneg_left h (div_nonneg ha hb.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hb.ne'] at l
  linarith only [l]

theorem pay_corrected (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    keep n k r * (1/(k:ℝ) * (upWeight k r * lastMean r a H - c01 r a H)) ≤
    dot (layer (r-1) (ground a)) (liftPart r a H) (paidField k r a G H) := by
  have h := mul_le_mul_of_nonneg_left (last_pay a hk hr pop ls p) (keep_nonneg hk hr pop)
  rw [← short_value (off_size hk hr pop).2.2] at h
  apply h.trans
  rw [dot,← avg_mul_left]
  refine avg_mono fun Y hy => ?_
  have no : a ∉ Y := fun e => notMem_erase _ _ ((mem_powersetCard.mp hy).1 e)
  obtain ⟨lo,le⟩ := lifted ha hr p hy
  rw [mul_left_comm]
  by_cases pos : 0 < H Y
  · rw [corrected_value hk hr pop a G H hy]
    exact mul_le_mul_of_nonneg_left
      (hold (mul_nonneg (rate_pos hr (off_size hk hr pop).2.1).le (up_nonneg hk hr))
        (low_pos hk hr) (paid hk hr pop ls p pos no (ha.last Y))) lo
  have z := le_antisymm (le.trans (le_of_not_gt pos)) lo
  simp [z]

#print axioms keep_nonneg
#print axioms corrected_value
#print axioms pay_corrected
end Erdos1020.Slice.Ordered.Sections
