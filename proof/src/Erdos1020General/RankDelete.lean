import Erdos1020General.RankNoise
import Erdos1020General.OuterHalfParent
import Erdos1020General.OuterCutPSD
import Erdos1020General.TailSpectral

/-! Express the nonlinear slack as the disjoint image of the projection remainder. Constants disappear under deletion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Outer

theorem cut_congr {F J : Row n → ℝ} (hr : 2 ≤ r)
    (h : ∀ X ∈ space r (Fin n), F X = J X) : cut r F = cut r J := by
  unfold cut
  congr 1
  apply JointAvg.congr
  intro X hx Y hy
  have ly : Y ∈ space (r-1) (Fin n) :=
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩
  have t : extend Y F = extend Y J :=
    avg_congr fun I hi => h _ (on_extension hr ly hi).1
  rw [increment,increment,h X hx,t]

variable (f : Frame m r M T)
include f

theorem cut_tail (G : Family n) (H : Row n → ℝ) :
    cut r (tail m r G H) =
      cut r (K r univ (rest r (upperTest m r G H))) / (rate n r*lowWeight (m+1) r)^2 := by
  have hn := f.room_all
  have hr := f.hr
  have hk := f.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have e : 2*r ≤ Fintype.card (Fin n) := by simpa
  rw [← cut_residual (by omega) f.within.le r 0]
  apply cut_congr (by omega)
  intro X hx
  have u := op_rest (by omega) e (upperTest m r G H) hx
  rw [higher_rep hk (by omega) f.within, op, card_univ, Fintype.card_fin,ratio_one] at u
  change _ = _ * tail m r G H X at u
  rw [Outer.residual]
  apply mul_left_cancel₀ b.ne'
  rw [← u]
  unfold rate
  field_simp
  <;> ring

theorem two_factors (hm : 3 ≤ m) :
    Slice.factor n r r 1 ≤ 1/2 ∧
    Slice.factor n r r 2 ≤ rate n r ^ 2 * xParam m ^ 2 := by
  have hr := f.hr
  have hn := f.room_all
  have h : 2*r ≤ n-r := by
    have e := (off_size f.hm (by omega) f.ground).1
    have g : 3*r ≤ m*r := Nat.mul_le_mul_right _ hm
    omega
  have s : rate n r ≤ 1/2 := by
    rw [rate,div_le_div_iff₀ (by exact_mod_cast (show 0 < n-r by omega)) (by norm_num)]
    rw [one_mul,mul_comm]
    exact_mod_cast h
  have a : EMC.Spec.ratio r (n-r) 2 = rate n r * lo r (n-r) := by
    rw [ratio_step r (n-r) 1,ratio_one,rate,lo]
    ring
  unfold Slice.factor
  rw [a,ratio_one,← rate,← sq,← sq,mul_pow]
  exact ⟨by nlinarith only [s,rate_pos (by omega) f.within],
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lo_nonneg _ _) (lo_bound f.hm hr f.ground) 2)
      (sq_nonneg _)⟩

#print axioms cut_tail
#print axioms two_factors
end Erdos1020.Slice.Traces.Low
