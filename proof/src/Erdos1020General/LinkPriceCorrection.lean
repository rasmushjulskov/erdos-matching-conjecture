import Erdos1020General.LinkPriceResponse
import Erdos1020General.LinkPriceResidual

/-! The covariance correction is controlled jointly by the linear
variance and the residual square. No sign is needed on the parent. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}
variable {S : Row n} {t : ℕ}

theorem kap_mono {P : ℕ} (ht : 1 ≤ t) (h : t ≤ r) (room : 2*r ≤ P) :
    kap P t ≤ kap P r := by
  have hp : (0:ℝ) < P-1 := sub_pos.mpr (by exact_mod_cast (show 1 < P by omega))
  have b : (t:ℝ) ≤ r := by exact_mod_cast h
  have g : (r:ℝ)+t ≤ P := by exact_mod_cast (show r+t ≤ P by omega)
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr g)])
    (mul_nonneg (Nat.cast_nonneg P) hp.le)

theorem lin_le (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    (ht : 1 ≤ t) (h : t ≤ r) :
    dot (layer t (ground a)) (linearOff m r a G H) (linearOff m r a G H) ≤
      energyOff m r a G H := by
  have hr := p.hr
  have room := Peak.room p a
  have z := minus_zero p a G H
  dsimp only [energyOff,linearOff]
  rw [lin_var ht (h.trans_lt room) z,lin_var (by omega : 1 ≤ r) room z]
  exact mul_le_mul_of_nonneg_right
    (kap_mono ht h (steps a p.hm hr p.ground).room) (sum_nonneg fun _ _ => sq_nonneg _)

theorem parent_square (ht : 1 ≤ t) (h : t ≤ S.card) (f : Row n → ℝ) :
    dot (layer (t-1) S) (parent t S f) (parent t S f) ≤ dot (layer t S) f f := by
  rw [dot,dot,← parent_avg ht h]
  refine avg_mono fun Y hy => ?_
  rw [parent_eq ht h hy,parent_eq ht h hy]
  have u := pair_nn (outside_nonempty ht h hy) (fun i => f (insert i Y))
  exact sub_nonneg.mp u

theorem upper_distance (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    let f := fun X => U m r a G H X-Peak.center m r a G H
    dot (children r a) f f ≤ energyOff m r a G H + xParam m^2*Peak.cost m r G H := by
  let L := linearOff m r a G H
  let D := residue r a (scaled m r G H)
  have hr := p.hr
  have v := residue_van a (by omega : 1 ≤ r) (extra_room p) (scaled m r G H)
  have z : dot (children r a) D L = 0 := vanish (by omega) v _
  have g : dot (children r a) (fun X => L X+D X) (fun X => L X+D X) =
      dot (children r a) L L + dot (children r a) D D := by
    rw [add,comm _ L,add,comm _ D (fun X => L X+D X),add,comm _ L D,z]
    ring
  apply le_trans _ (add_le_add (lin_le p a G H (by omega : 1 ≤ r-1) (by omega))
    (free_forms p a G H).1)
  apply le_of_eq
  rw [← g]
  apply avg_congr
  intro X hx
  have e := on_field p G H hx
  dsimp only [Peak.U,Peak.center,L,D,linearOff]
  rw [e]
  ring

def deltaZ (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  zed m r a G H Y-Peak.center m r a G H

theorem lower_distance (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    let f := deltaZ m r a G H
    dot (parents r a) f f ≤ energyOff m r a G H + xParam m^2*Peak.cost m r G H := by
  have h := p.hr
  have g := Peak.room p a
  have ht : 1 ≤ r-1 := by omega
  have sz : r-1 ≤ (ground a).card := by omega
  let f := fun X => U m r a G H X-Peak.center m r a G H
  have e (Y) (hy : Y ∈ parents r a) : parent (r-1) (ground a) f Y = deltaZ m r a G H Y := by
    unfold f
    rw [parent_eq ht sz hy,avg_sub,avg_const (outside_nonempty ht sz hy),zed_avg p hy]
    rfl
  apply le_trans _ ((parent_square ht sz f).trans (upper_distance p a G H))
  exact le_of_eq (avg_congr fun Y hy => by rw [e Y hy])

theorem correction (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    {W : Row n → ℝ} (hw : ∀ Y ∈ parents r a, 0 ≤ W Y ∧ W Y ≤ 1) :
    (avg (parents r a) fun Y => linearOff m r a G H Y*deltaZ m r a G H Y*W Y) ≤
      energyOff m r a G H + xParam m^2*Peak.cost m r G H := by
  have hr := p.hr
  have v := (lin_le p a G H (by omega : 1 ≤ r-1-1) (by omega)).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg (xParam m)) (cost_nn p G H a)))
  have d := lower_distance p a G H
  have e {x y w : ℝ} (h : 0 ≤ w ∧ w ≤ 1) : 2*(x*y*w) ≤ x*x+y*y := by
    linarith only [mul_nonneg h.1 (sq_nonneg (x-y)),
      mul_nonneg (sub_nonneg.mpr h.2) (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  have b := avg_mono fun Y hy =>
    e (x := linearOff m r a G H Y) (y := deltaZ m r a G H Y) (hw Y hy)
  rw [avg_mul_left,avg_add] at b
  change dot (parents r a) (linearOff _ _ _ _ _) (linearOff _ _ _ _ _) ≤ _ at v
  unfold dot at v d
  linarith only [b,d,v]

#print axioms upper_distance
#print axioms lower_distance
#print axioms correction
end Erdos1020.Slice.LinkPrice
