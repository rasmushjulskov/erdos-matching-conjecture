import Erdos1020General.RankRecover

/-! The corrected disjoint average is a lower bound on every successful parent avoiding the last point. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

theorem compare_last (f : Frame m r M T) (hm : 4 ≤ m) (ha : Final i)
    (ls : LSStatement m r) (p : Pair (m+1) r G H) (hy : Y ∈ layer (r-1) (ground i))
    (pos : 0 < H Y) : estimate m r i G H Y ≤ Z m r G H Y := by
  have hr := f.hr
  have df := den_pos f.hm (by omega) f.ground
  have out : i ∉ Y := fun h => notMem_erase i _ ((mem_powersetCard.mp hy).1 h)
  have pay := Ordered.Sections.retained f.hm (by omega) f.ground ls p pos out (ha.last _)
  have nn : 0 ≤ K (r-1) (ground i) (Ordered.Sections.delta i G H) Y := by
    refine div_nonneg (sum_nonneg fun X hx => ?_) (Nat.cast_nonneg _)
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
    exact sub_nonneg.mpr (Ordered.Sections.chain p (a := i) (Y := X)
      (mem_powersetCard.mpr ⟨sub.trans sdiff_subset,sz⟩))
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_left df).mp
  rw [recover f G H hy]
  apply sub_nonneg.mpr
  apply (mul_le_mul_of_nonneg_right (charge_low f hm) nn).trans
  unfold den at df
  rw [div_mul_eq_mul_div,div_le_iff₀ df] at pay
  rw [mul_comm (den n m r)]
  exact pay

#print axioms compare_last
end Erdos1020.Slice.Traces.Low
