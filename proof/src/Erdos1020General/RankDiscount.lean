import Erdos1020General.RankRevenue

/-! Normalize the discount without a lower bound on the origin price. Its lift has variance at most one quarter. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def rebate (m r : ℕ) (G : Family n) (H : Row n → ℝ) (P Q : ℝ → ℝ) (a : ℝ) (Y : Row n) :=
  discount m r G H P Q a Y/a

variable {c h v a k s u : ℝ} {P Q : ℝ → ℝ}
    (p : Pair (m+1) r G H) (cap : Cap m r G H c h)
    (g : Curve.Quote c h (inclusion m r) v a k s u P Q)

include p cap g

theorem discount_range {Y : Row n} (hy : Y ∈ space (r-1) (Fin n)) :
    0 ≤ discount m r G H P Q a Y ∧ discount m r G H P Q a Y ≤ a := by
  rcases (p.range Y).1.eq_or_lt with z|z
  · simpa only [discount,← z,zero_mul,le_refl,true_and] using g.pos
  have t := g.keep _ (cap Y hy z).1
  refine ⟨mul_nonneg z.le (sub_nonneg.mpr t.2.1),?_⟩
  apply (mul_le_of_le_one_left (sub_nonneg.mpr t.2.1) (p.range Y).2).trans
  exact sub_le_self _ t.1

theorem rebate_range : Probability r (nested (r-1) (rebate m r G H P Q a)) := by
  intro X hx
  apply avg_range
  intro Y hy
  have t := discount_range p cap g (Y := Y)
    (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩)
  exact ⟨div_nonneg t.1 g.pos,div_le_one_of_le₀ t.2 g.pos⟩

theorem rebate_eq {Y : Row n} (hy : Y ∈ space (r-1) (Fin n)) :
    a * rebate m r G H P Q a Y = discount m r G H P Q a Y := by
  rcases g.pos.eq_or_lt with e|e
  · have t := discount_range p cap g hy
    rw [show a*rebate m r G H P Q a Y = 0 by rw [← e,zero_mul]]
    exact le_antisymm t.1 (t.2.trans e.ge)
  exact mul_div_cancel₀ _ e.ne'

theorem discount_mean (f : Frame m r M T) :
    let U := avgSlack m r G H
    let F := nested (r-1) (rebate m r G H P Q a)
    ip (r-1) (discount m r G H P Q a) (eps m r G H) =
      U*(held m r G H P Q-a*mean (r-1) H) - a*ip r F (tail m r G H) := by
  have hr := f.hr
  dsimp only [held]
  rw [adj_extend (by omega) f.within.le]
  unfold ip dot mean
  rw [← avg_mul_left,← avg_sub,← avg_mul_left,← avg_mul_left,← avg_sub]
  apply avg_congr
  intro Y hy
  dsimp only
  rw [← mul_assoc,rebate_eq p cap g hy]
  unfold discount eps
  ring

theorem held_pos : 0 ≤ held m r G H P Q := by
  refine div_nonneg (sum_nonneg fun Y hy => ?_) (Nat.cast_nonneg _)
  rcases (p.range Y).1.eq_or_lt with e|e
  · rw [← e,zero_mul]
  exact mul_nonneg e.le (g.keep _ (cap Y hy e).1).1

#print axioms rebate_range
#print axioms discount_mean
#print axioms held_pos
end Erdos1020.Slice.Traces.Low
