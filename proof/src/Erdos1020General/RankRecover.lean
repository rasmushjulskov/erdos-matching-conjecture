import Erdos1020General.RankMean

/-! The exact difference between the parent slack and the off-label test. The full link pays for its correction. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

def liftCharge (n m r : ℕ) := xParam m*(1+rate n r)*upWeight m r

variable (f : Frame m r M T)
include f

theorem charge_low (hm : 4 ≤ m) : liftCharge n m r ≤ lowWeight m r := by
  have hr := f.hr
  have h := Weights.third f.hm (by omega : 2 ≤ r)
  have a : upWeight m r ≤ 2/3 := by unfold upWeight;linarith
  have q : xParam m ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have u : rate n r ≤ 1/2 := by
    rw [rate_eq f.hm hr f.ground,div_le_iff₀ (gap_positive f.hm hr)]
    linarith only [q,half_gap f.hm hr]
  have z : 1+rate n r ≤ 3/2 := by linarith only [u]
  have t := mul_le_mul q z (by unfold rate;positivity) (by norm_num)
  exact (mul_le_mul t a (up_nonneg f.hm (by omega)) (by norm_num)).trans
    ((by norm_num : (1:ℝ)/4*(3/2)*(2/3) ≤ 1/3).trans h)

theorem split_diff (G : Family n) (H : Row n → ℝ) (hy : Y ∈ layer (r-1) (ground i)) :
    let J := upperTest m r G H
    K r (ground i) (liftDiff m r i G H) Y =
      K r univ J (insert i Y) - K (r-1) (ground i) (part i J) Y +
        (1+rate n r)*upWeight m r*K (r-1) (ground i) (Ordered.Sections.delta i G H) Y := by
  have hr := f.hr
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have room : r ≤ (ground i \ Y).card := by
    have := f.room_all
    rw [card_sdiff_of_subset sub,sz,ground,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]; omega
  dsimp only
  rw [K_erase,ground,K_part _ (by omega)]
  have s (J : Row n → ℝ) := K_nested (X := Y) (S := ground i) room J
  dsimp only [ground] at s
  rw [← s H,← s (liftPart r i H),← s (Ordered.Sections.delta i G H)]
  unfold liftDiff primed corrected K remR
  rw [avg_add,avg_sub,avg_add,avg_mul_left,avg_mul_left,avg_mul_left]
  ring

theorem recover (G : Family n) (H : Row n → ℝ) (hy : Y ∈ layer (r-1) (ground i)) :
    let U := slack m r G H (insert i Y)
    den n m r * (Z m r G H Y-estimate m r i G H Y) =
      den n m r * U - liftCharge n m r * K (r-1) (ground i) (Ordered.Sections.delta i G H) Y := by
  have hr := f.hr
  have hm := f.hm
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have out : i ∉ Y := fun h => notMem_erase i _ (sub h)
  have a := rate_pos (by omega) f.within
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have z := z_value f G H (Y := Y) (mem_powersetCard.mpr ⟨subset_univ _,sz⟩)
  have u : estimate m r i G H Y = unit m r * K r (ground i) (liftDiff m r i G H) Y :=
    avg_mul_left _ _ _
  have e : den n m r * unit m r = xParam m := by
    rw [den,unit,mul_assoc,mul_div_cancel₀ _ b.ne',rate_eq hm hr f.ground,
      div_mul_cancel₀ _ (gap_positive hm hr).ne']
  have t := split_K hm (by omega) f.ground sz out (upperTest m r G H)
  dsimp only
  rw [mul_sub,u,← mul_assoc,e,split_diff f G H hy]
  rw [z] at t
  unfold den slack liftCharge xParam ground
  rw [mul_div_cancel₀ _ (mul_pos a b).ne']
  linarith only [t]

#print axioms charge_low
#print axioms split_diff
#print axioms recover
end Erdos1020.Slice.Traces.Low
