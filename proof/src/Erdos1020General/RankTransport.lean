import Erdos1020General.RankUpper
import Erdos1020General.SectionProduct

/-! Transport a centered increment through the disjoint operator on the two adjacent layers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {Y : Row n} (f : Frame m r M T)
include f

theorem off_room (hy : Y ∈ space (r-1) (Fin n)) : 1+r ≤ Yᶜ.card := by
  have hr := f.hr
  have e := Nat.mul_le_mul_right r f.hm
  rw [outside f hy]
  omega

theorem z_value (G : Family n) (H : Row n → ℝ) (hy : Y ∈ space (r-1) (Fin n)) :
    K r univ (upperTest m r G H) Y =
      upWeight m r-rate n r*lowWeight (m+1) r * Z m r G H Y := by
  have hr := f.hr
  have hm := f.hm
  have a := rate_pos (by omega) f.within
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  unfold Z slack
  rw [extend_affine (off_room f hy),mul_div_cancel₀ _ (mul_pos a b).ne',sub_sub_cancel]

theorem off_L (G : Family n) (H : Row n → ℝ) (hy : Y ∈ space (r-1) (Fin n)) :
    K r univ (linear m r G H) Y = -xParam m * linear m r G H Y := by
  have hr := f.hr
  have hm := f.hm
  have e : r ≤ Yᶜ.card := by have := off_room f hy; omega
  have a : lin (label m r G H) Yᶜ = -linear m r G H Y := by
    change lin _ (univ \ Y) = _
    rw [lin,sum_outside,label_zero,zero_sub]
    rfl
  change avg (layer r Yᶜ) (lin (label m r G H)) = _
  rw [restricted_lin _ e,outside f hy,Nat.cast_mul,a,xParam]
  field_simp

theorem off_prod (G : Family n) (H : Row n → ℝ) (hy : Y ∈ space (r-1) (Fin n)) :
    let L := linear m r G H
    K r univ (fun X => upperTest m r G H X*L X) Y =
      lowWeight (m+1) r * (energy m r G H+K r univ (prod m r G H) Y) -
        upWeight m r*xParam m * L Y := by
  have hr := f.hr
  have hm := f.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have e : r ≤ Yᶜ.card := by have := off_room f hy; omega
  have ne : (layer r (univ \ Y)).Nonempty := powersetCard_nonempty.mpr e
  have v := avg_const ne (energy m r G H)
  dsimp only
  rw [mul_assoc (upWeight m r)]
  have z := off_L f G H hy
  rw [neg_mul] at z
  rw [sub_eq_add_neg, ← mul_neg,← z]
  unfold K
  rw [← v,← avg_add,← avg_mul_left,← avg_mul_left,← avg_add]
  exact avg_congr fun X _ => by unfold prod; field_simp; ring

theorem centered_transport (G : Family n) (H J : Row n → ℝ) (hy : Y ∈ space (r-1) (Fin n)) :
    let L := linear m r G H
    let d := ((m:ℝ)-1)*r
    d*extend Y (fun X => Outer.increment L X Y * K r univ J X) =
      -(xParam m * L Y * K r univ J Y) - K r univ (fun X => J X*L X) Y := by
  have hr := f.hr
  have hm := f.hm
  have t := conditional_transport (off_room f hy) (label m r G H) 1 J
  rw [(spare (by omega) f.room_all hy).2,spare_count hm (by omega) f.ground] at t
  simp only [one_mul,show lin (label m r G H) univ = 0 from label_zero _ _ _ _] at t
  let L := linear m r G H
  have q : extend Y (fun X => Outer.increment L X Y * K r univ J X) =
      extend Y (fun X => (L X-L Y)*K r univ J X) + (1-gap m r)*L Y*K r univ J Y := by
    rw [← extend_K (off_room f hy) J]
    unfold extend
    rw [← avg_mul_left,← avg_add]
    refine avg_congr fun I _ => ?_
    dsimp only [Outer.increment,L]
    rw [label_extend f G H hy]
    ring
  dsimp only
  rw [q,mul_add,← mul_assoc,← mul_assoc]
  have p : ((m:ℝ)-1)*r*(1-gap m r) = 1-xParam m := by
    unfold gap xParam
    field_simp
    ring
  rw [p]
  unfold L linear
  linarith only [t]

#print axioms z_value
#print axioms off_prod
#print axioms centered_transport
end Erdos1020.Slice.Traces.Low
