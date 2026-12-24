import Erdos1020General.RankResponse
import Erdos1020General.OuterCross

/-! The centered product on the lower layer and the linear label after one deletion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def projected (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  K r univ (prod m r G H)

variable (f : Frame m r M T)
include f

theorem kcenter (G : Family n) (H : Row n → ℝ) :
    mean (r-1) (projected m r G H) = 0 := by
  have hn := f.room_all
  have u : (univ : Row n).card = n := by simp
  exact (avg_disj_marginal _ (r-1) r (by omega) _).trans (prod_mean f _ _)

theorem parent_factor : Slice.factor n r (r-1) 1 = xParam m^2*remR r/gap m r := by
  have hr := f.hr
  have hm := f.hm
  have e := f.ground
  rw [Nat.succ_mul] at e
  have b : n-(r-1) = m*r := by omega
  have g : (r:ℝ) ≠ 0 := by positivity
  have a : (r:ℝ) / (n-r:ℕ) = xParam m / gap m r := rate_eq hm hr f.ground
  rw [Slice.factor,ratio_one,ratio_one,b,Nat.cast_mul,remR,Ordered.Sections.R]
  rw [show ((r-1:ℕ):ℝ)/(n-r:ℕ) = ((r-1:ℕ):ℝ)/r*((r:ℝ)/(n-r:ℕ)) by
    rw [← mul_div_assoc,div_mul_cancel₀ _ g],a,xParam]
  have t := gap_positive hm hr
  field_simp

theorem lower_projection (G : Family n) (H : Row n → ℝ) :
    let J := projected m r G H
    ip (r-1) J J ≤ xParam m^2*remR r/gap m r * ip r (prod m r G H) (prod m r G H) := by
  have hn := f.room_all
  have h : (univ : Row n).card = n := by simp
  have u := cross_bound (s := (univ : Row n)) (by omega : r+(r-1) ≤ _)
    1 (prod m r G H) (Van.centered (prod_mean f G H))
  rw [h,parent_factor f] at u
  exact u

theorem product_cap (p : Pair (m+1) r G H) (ha : 0 ≤ 2*upWeight m r-1) :
    let b := lowWeight (m+1) r
    let v := energy m r G H
    ip r (prod m r G H) (prod m r G H) ≤
      v*((upWeight m r/b)^2-v) := by
  have hm := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  apply (mul_le_mul_iff_right₀ (pow_pos b 2)).mp
  have e := product_norm f p ha 0
  dsimp only at e ⊢
  rw [div_pow,← mul_assoc, mul_comm _ (energy m r G H), mul_assoc,
    mul_sub, mul_div_cancel₀ _ (pow_pos b 2).ne']
  linarith only [e]

theorem lower_linear (G : Family n) (H : Row n → ℝ) :
    ip (r-1) (linear m r G H) (linear m r G H) ≤ energy m r G H := by
  have hr := f.hr
  have hn := f.room_all
  have e : (0:ℝ) < n-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have a : (2:ℝ)*r ≤ n := by exact_mod_cast hn
  have k : kap n ((r-1:ℕ):ℝ) ≤ kap n r := by
    rw [kap,kap,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [a]
  let c := label m r G H
  have p := variance_eq (by omega : 1 ≤ r-1) (by omega : r-1 < n) (label_zero m r G H)
  have g : ip (r-1) (linear m r G H) (linear m r G H) = variance (r-1) c := by
    rw [p]
    simp only [ip,dot,linear,mean,sq]
  rw [g]
  exact mul_le_mul_of_nonneg_right k (sum_nonneg fun i _ => sq_nonneg _)

#print axioms lower_projection
#print axioms product_cap
#print axioms lower_linear
end Erdos1020.Slice.Traces.Low
