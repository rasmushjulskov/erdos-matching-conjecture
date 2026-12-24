import Erdos1020General.LinkPriceFlow

/-! The signed flow has nonnegative deletion average against the
through weight, even after multiplication by any nonnegative function
of the upper row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}
variable {X Y : Row n} {i j : Fin n}

theorem order_minus (p : Frame m r M T) (h : Left univ (scaled m r G H))
    (hi : i ∈ ground a) (hj : j ∈ ground a) (ij : i ≤ j) :
    minus m r a G H j ≤ minus m r a G H i := by
  rcases ij.eq_or_lt with rfl | e
  · exact le_rfl
  have hr := p.hr
  have room := Peak.room p a
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (ordered_links (h.restrict (subset_univ _)) (by omega : 1 ≤ r) room.le hi hj e)
    le_rfl) (inflation_pos (by omega : 1 ≤ r) room).le

theorem order_part (o : Pair (m+1) r G H) (hx : X ⊆ ground a)
    (hi : i ∈ X) (hj : j ∈ X) (ij : i ≤ j) :
    part a H (X.erase i) ≤ part a H (X.erase j) := by
  have e := o.dec.erase (show i ∈ insert a X from mem_insert_of_mem hi) (mem_insert_of_mem hj) ij
  rw [erase_insert_of_ne (mem_erase.mp (hx hi)).1.symm,
    erase_insert_of_ne (mem_erase.mp (hx hj)).1.symm] at e
  exact e

theorem ordered_delete {t : ℕ} {u : Fin n → ℝ} {F : Row n → ℝ} (ht : 1 ≤ t)
    (hs : X.card = t)
    (ord : ∀ i ∈ X, ∀ j ∈ X, i ≤ j → F (X.erase i) ≤ F (X.erase j) ∧ u j ≤ u i) :
    0 ≤ avg (layer (t-1) X) (fun Y => F Y * (lin u X - t*(lin u X-lin u Y))) := by
  have e : ∑ i ∈ X, F (X.erase i) * (lin u X-t*(lin u X-lin u (X.erase i))) =
      ∑ i ∈ X, ∑ j ∈ X, flux F u X i j := by
    refine sum_congr rfl fun i hi => ?_
    have f : lin u X-lin u (X.erase i) = u i := by
      unfold lin
      rw [sum_erase_eq_sub hi]; ring
    rw [f]
    unfold flux lin
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hs]
  rw [delete_avg ht hs,e,symmetrize]
  refine div_nonneg (sum_nonneg fun i hi => sum_nonneg fun j hj =>
    div_nonneg ?_ (by norm_num)) (Nat.cast_nonneg _)
  unfold flux
  rcases le_total i j with u|u
  · obtain ⟨a,b⟩ := ord i hi j hj u
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  obtain ⟨a,b⟩ := ord j hj i hi u
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem flow_nonneg (p : Frame m r M T) (o : Pair (m+1) r G H)
    (h : Left univ (scaled m r G H)) (hx : X ∈ children r a) :
    0 ≤ avg (layer (r-1-1) X) (fun Y => part a H Y*flow m r a G H X Y) := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have hr := p.hr
  have ht : 1 ≤ r-1 := by omega
  have e := ordered_delete (F := part a H) (u := minus m r a G H) ht sz
    (fun _ hi _ hj le => ⟨order_part o sub hi hj le,order_minus p h (sub hi) (sub hj) le⟩)
  have f := mul_nonneg (div_nonneg (Low.gap_positive p.hm hr).le
    (zero_le_one.trans (width_ge m hr))) e
  rw [← avg_mul_left,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at f
  apply f.trans_eq
  exact avg_congr fun Y _ => by rw [flow_delete hr,mul_left_comm]; rfl

theorem flow_weighted (p : Frame m r M T) (o : Pair (m+1) r G H)
    (h : Left univ (scaled m r G H)) {F : Row n → ℝ} (pos : ∀ X, 0 ≤ F X) (a : Fin n) :
    0 ≤ avg (parents r a) fun Y => avg (ground a \ Y) fun i =>
      part a H Y * flow m r a G H (insert i Y) Y * F (insert i Y) := by
  have hr := p.hr
  have g := Peak.room p a
  rw [← inside_pair (by omega : 1 ≤ r-1) (by omega : r-1 ≤ (ground a).card)
    (fun X Y => part a H Y * flow m r a G H X Y * F X)]
  refine div_nonneg (sum_nonneg fun X hx => ?_) (Nat.cast_nonneg _)
  rw [avg_mul_right]
  exact mul_nonneg (flow_nonneg p o h hx) (pos X)

#print axioms ordered_delete
#print axioms flow_weighted
end Erdos1020.Slice.LinkPrice
