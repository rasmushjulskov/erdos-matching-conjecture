import Erdos1020General.LinkPriceRates

/-! Three residual estimates on the section through a label. The first
and third follow from the free-section forms. For the second we take
the complement and then apply disjoint contraction in degree two. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}

theorem parent_cap {t : ℕ} {S : Row n} {u : Row n → ℝ} (ht : 2 ≤ t)
    (room : 2*t ≤ S.card) (v : Van S t 2 u) :
    dot (layer (t-1) S) (parent t S u) (parent t S u) ≤
      Slice.factor S.card (S.card-t) (t-1) 2 * dot (layer t S) u u := by
  have b := cross_bound (show t+(S.card-t) ≤ S.card by omega) 2 u v
  have e : Slice.factor S.card t (S.card-t) 2 = 1 := by
    rw [Slice.factor,Nat.sub_sub_self (by omega : t ≤ S.card),
      ratio_self ht,ratio_self (by omega : 2 ≤ S.card-t),one_mul]
  rw [e,one_mul] at b
  exact (cross_bound (show S.card-t+(t-1) ≤ S.card by omega) 2 _
    (v.applyK (l := S.card-t) le_rfl)).trans (mul_le_mul_of_nonneg_left b (Peak.factor_nn ..))

theorem second_factor (p : Frame m r M T) (a : Fin n) :
    Slice.factor (ground a).card ((ground a).card-(r-1)) (r-1-1) 2 = lam₂ m r := by
  have hr := p.hr
  have hm := p.hm
  have h := sizes a hm hr p.ground
  have q : (ground a).card-(r-1-1) = m*r := by omega
  have b := Nat.mul_le_mul_right r hm
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have z : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [Slice.factor,q,Nat.sub_sub_self (by omega : r-1 ≤ (ground a).card),h.2.2,
    previous (by omega : 1 ≤ m*r) (by omega),previous (by omega : 1 ≤ r-1) (by omega),
    lam₂,(gaps hm hr).2.1,Sections.R,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_mul]
  push_cast
  field_simp
  ring

theorem residual_bounds (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    let S := ground a
    let t := r-1
    let D := layer t S
    let B := layer (t-1) S
    let u := residue r a (scaled m r G H)
    let v := parent t S u
    let L := xParam m^2*Peak.cost m r G H
    dot D u u ≤ L ∧ dot B v v ≤ lam₂ m r*L ∧
      dot D u u-dot B v v ≤ 2*(1-lam m r)*L := by
  have hr := p.hr
  have b := (steps a p.hm hr p.ground).room
  have h := free_forms p a G H
  have e := parent_cap (by omega : 2 ≤ r-1) (by omega : 2*(r-1) ≤ (ground a).card)
    (residue_van a (by omega) (extra_room p) (scaled m r G H))
  have g := h.2.1
  dsimp only at g ⊢
  rw [grad_form] at g
  refine ⟨h.1,?_,?_⟩
  · rw [← second_factor p a]
    exact e.trans (mul_le_mul_of_nonneg_left h.1 (Peak.factor_nn ..))
  apply (mul_le_mul_iff_right₀ (time_pos (by omega : 1 ≤ r-1)
    (by omega : r-1 ≤ (ground a).card))).mp
  rw [← mul_assoc, mul_left_comm (time ..) 2,time_eq p,mul_one]
  exact g

#print axioms parent_cap
#print axioms second_factor
#print axioms residual_bounds
end Erdos1020.Slice.LinkPrice
