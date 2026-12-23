import Erdos1020General.RankCenter

/-! Shifting bounds the flux against every price dominated on the successful upper rows. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def paid (m r : ℕ) (G : Family n) (H F : Row n → ℝ) :=
  JointAvg r (fun X Y => H Y * flow m r G H X Y * F X)

variable (f : Frame m r M T)
include f

theorem paid_id (G : Family n) (H F : Row n → ℝ) :
    paid m r G H F = gap m r/normF m r * moment r H (label m r G H) F r := by
  unfold paid moment
  rw [← JointAvg.scale]
  apply JointAvg.congr
  intro X hx Y hy
  have ly : Y ∈ space (r-1) (Fin n) :=
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩
  rw [flow_delete f G H ly]
  unfold linear
  ring

theorem paid_nonneg (p : Pair (m+1) r G H)
    {F : Row n → ℝ} (pos : ∀ X ∈ G, 0 ≤ F X) : 0 ≤ paid m r G H F := by
  have hr := f.hr
  have hm := f.hm
  rw [paid_id f]
  apply mul_nonneg (div_nonneg (gap_positive hm hr).le (Ordered.Sections.factor_pos _ _).le)
  exact p.moment_nonneg (by omega)
    (p.ordered (by omega) f.within (up_nonneg hm (by omega))
      (low_pos hm (by omega)).le (low_pos (by omega) (by omega)).le) pos

theorem flow_mean (G : Family n) (H : Row n → ℝ) :
    JointAvg r (fun X Y => H Y*flow m r G H X Y) =
      ip r (nested (r-1) H) (slack m r G H) + ip (r-1) H (eps m r G H) := by
  have hr := f.hr
  rw [couples (by omega) f.within.le,adj_extend (by omega) f.within.le]
  unfold ip dot
  rw [← avg_add]
  apply avg_congr
  intro Y hy
  have z := Outer.jump_zero f.within hy (linear m r G H)
  have he := extend_constant (Y := Y) (card_pos.mpr (Clip.space_free f.within hy))
    (extend Y (linear m r G H))
  have u : extend Y (fun X => H Y*flow m r G H X Y) =
      H Y*extend Y (linear m r G H) := by
    unfold flow extend
    unfold extend at z he
    rw [avg_mul_left,avg_sub,avg_mul_left,z,mul_zero,sub_zero,he]
  rw [u,z_eps f G H hy,Z]
  ring

theorem flow_ceiling (p : Pair (m+1) r G H) (ls : LSStatement m r)
    {P : ℝ → ℝ} {a : ℝ} (price : ∀ u, 0 ≤ u → P u ≤ a) :
    paid m r G H (fun X => P (slack m r G H X)) ≤
      a*(ip r (nested (r-1) H) (slack m r G H) + ip (r-1) H (eps m r G H)) := by
  have hr := f.hr
  have c := paid_nonneg f p (F := fun X => a-P (slack m r G H X))
    fun X hx => sub_nonneg.mpr (price _ (p.localizes f.hm (by omega) f.ground ls X hx).1)
  rw [← flow_mean f]
  apply sub_nonneg.mp
  apply c.trans
  unfold paid
  rw [← JointAvg.scale,← JointAvg.sub]
  exact JointAvg.mono fun X _ Y _ => le_of_eq (by ring)

#print axioms paid_nonneg
#print axioms flow_mean
#print axioms flow_ceiling
end Erdos1020.Slice.Traces.Low
