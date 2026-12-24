import Erdos1020General.RankPositive
import Erdos1020General.RankRecoverBound

/-! The shortfall on parents missing the last point and the elementary cost of the other parents. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

def scatter (n m r : ℕ) := sigma2 m r * signalCap n m r

structure Penalty (n m r : ℕ) (u t : ℝ) : Prop where
  pos : 0 < u
  width : scatter n m r ≤ 4*(xParam m*u)
  depth : scatter n m r*t ≤ 4*(xParam m*u)^2

def missed (m r : ℕ) (G : Family n) (H : Row n → ℝ) (t : ℝ) (Y : Row n) :=
  H Y * max 0 (t-Z m r G H Y)

theorem factor_one (m r : ℕ) : 1 ≤ normF m r :=
  le_add_of_nonneg_right (by unfold Ordered.Sections.R; positivity)

variable {u t : ℝ} (f : Frame m r M T)
include f

theorem off_miss (hm : 4 ≤ m) (ha : Final i)
    (ls : LSStatement m r) (p : Pair (m+1) r G H) (q : Penalty n m r u t) :
    offMean r i (missed m r G H t) ≤
      offMean r i H * max 0 (t-meanSignal m r i G H) + xParam m*u := by
  have hr := f.hr
  have b := low_pos (by have := f.hm;omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have nn : 0 ≤ scatter n m r := by
    rw [scatter,← sigma_eq i f.hm hr f.ground]
    exact mul_nonneg (Outer.factor_nn _ _ _ _) (by unfold signalCap rate;positivity)
  have h := spread f p ha
  dsimp only at h
  rw [← mul_assoc,← scatter] at h
  have e := sub_room i f.room_all
  have ne : (layer (r-1) (ground i)).Nonempty := powersetCard_nonempty.mpr (by omega)
  exact shortfall_estimate ne (sample_mean f i G H) h nn (mul_pos (x_pos f.hm) q.pos)
    q.width q.depth (fun Y _ => p.range Y) (fun Y hy z => compare_last f hm ha ls p hy z)

theorem through_miss (i : Fin n) (ls : LSStatement m r) (p : Pair (m+1) r G H)
    (t0 : 0 ≤ t) :
    lastMean r i (missed m r G H t) ≤ lastMean r i H * t := by
  unfold lastMean
  rw [← avg_mul_right]
  apply avg_mono
  intro Y hy
  have hr := f.hr
  have e : insert i Y ∈ space (r-1) (Fin n) := by
    have out : i ∉ Y := fun h => notMem_erase i _ ((mem_powersetCard.mp hy).1 h)
    apply mem_powersetCard.mpr
    rw [card_insert_of_notMem out,(mem_powersetCard.mp hy).2]
    exact ⟨subset_univ _,by omega⟩
  dsimp only [part,missed]
  rcases (p.range (insert i Y)).1.eq_or_lt with z|z
  · rw [← z,zero_mul,zero_mul]
  have nn : 0 ≤ Z m r G H (insert i Y) := by
    rw [← w_id f.hm hr]
    exact mul_nonneg (incl_pos f.hm hr).le (parent_positive f p ls e z)
  exact mul_le_mul_of_nonneg_left (max_le t0 (sub_le_self _ nn)) z.le

theorem miss (hm : 4 ≤ m) (ha : Final i) (ls : LSStatement m r) (p : Pair (m+1) r G H)
    (t0 : 0 ≤ t) (q : Penalty n m r u t) :
    let h := mean (r-1) H
    shortfall m r G H t ≤ h * max 0 (t-meanSignal m r i G H) +
      xParam m*(u+remR r*h*t) := by
  have hr := f.hr
  have l := last_le f.hm (by omega) f.ground ha p
  let y := xParam m*remR r
  let h := mean (r-1) H
  let z := max 0 (t-meanSignal m r i G H)
  have y0 : 0 ≤ y := mul_nonneg (x_pos f.hm).le (by unfold remR Ordered.Sections.R;positivity)
  have z0 : 0 ≤ z := le_max_left _ _
  have g : offMean r i H ≤ normF m r*h := by
    have e : normF m r*h = offMean r i H+y*lastMean r i H := split_avg i f.hm (by omega) f.ground H
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg y0 l.1)
  have h0 := l.1.trans l.2.1
  have e : normF m r * shortfall m r G H t ≤ normF m r*(h*z)+(xParam m*u+y*(h*t)) := by
    have d : normF m r * shortfall m r G H t =
        offMean r i (missed m r G H t) + y*lastMean r i (missed m r G H t) :=
      split_avg i f.hm (by omega) f.ground (missed m r G H t)
    rw [d,← mul_assoc,← add_assoc]
    exact add_le_add ((off_miss f hm ha ls p q).trans
      (add_le_add (mul_le_mul_of_nonneg_right g z0) le_rfl))
      (mul_le_mul_of_nonneg_left ((through_miss f i ls p t0).trans
        (mul_le_mul_of_nonneg_right l.2.1 t0)) y0)
  apply (mul_le_mul_iff_right₀ (Ordered.Sections.factor_pos m r)).mp
  apply e.trans
  rw [mul_add]
  have a : 0 ≤ xParam m*u+y*(h*t) :=
    add_nonneg (mul_nonneg (x_pos f.hm).le q.pos.le) (mul_nonneg y0 (mul_nonneg h0 t0))
  apply add_le_add (le_refl _)
  apply (le_mul_of_one_le_left a (factor_one m r)).trans
  exact le_of_eq (by unfold normF y h;ring)

#print axioms off_miss
#print axioms through_miss
#print axioms miss
end Erdos1020.Slice.Traces.Low
