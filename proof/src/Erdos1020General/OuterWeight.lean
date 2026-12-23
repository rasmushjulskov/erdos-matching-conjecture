import Erdos1020General.OuterTilt

/-! Price a whole interval of counts by opposite ordering. The two
ratios will be used from one mark and from two marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i j s q a : ℕ}

def weight (a s m : ℕ) (g : ℕ → ℝ) :=
  ∑ j ∈ Icc a (min s m), g j

def paid (a s : ℕ) (M : Row n) (f : Row n → ℝ) (X : Row n) (g : ℕ → ℝ) :=
  ∑ j ∈ Icc a (min s M.card), g j*block s j M (fun Y => 1-f Y) X

theorem paid_nn {g : ℕ → ℝ} {f : Row n → ℝ} (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (nn : ∀ j ∈ Icc a (min s M.card), 0 ≤ g j) (X : Row n) :
    0 ≤ paid a s M f X g :=
  sum_nonneg fun j hj => mul_nonneg (nn j hj) (block_range h M X s j).1

theorem paid_marginal (hs : s ≤ r) (ht : r ≤ T.card) (M : Row n) (f : Row n → ℝ)
    (g : ℕ → ℝ) (a : ℕ) :
    (avg (layer r T) fun X => paid a s M f X g) = paid a s M f T g := by
  unfold paid
  rw [K5M2.avg_sum_fn]
  exact sum_congr rfl fun j _ => by rw [avg_mul_left,block_marginal hs ht]

theorem split_weight (h : 1 ≤ s) (hm : 1 ≤ m) (g : ℕ → ℝ) :
    weight 1 s m g = g 1+weight 2 s m g := by
  have e : Icc 1 (min s m) = insert 1 (Icc 2 (min s m)) := by ext j; simp; omega
  rw [weight,weight,e,sum_insert (by simp)]

theorem split_paid (h : 1 ≤ s) (hm : 1 ≤ M.card) (f : Row n → ℝ) (X : Row n)
    (g : ℕ → ℝ) :
    paid 1 s M f X g = g 1*single s M f X+paid 2 s M f X g :=
  split_weight h hm (fun j => g j*block s j M (fun Y => 1-f Y) X)

theorem weight_one (hd : Disjoint M T) (hs : s ≤ q) (hq : q ≤ T.card) :
    weight 1 s M.card (chance s M.card q) = 1-avoid s M.card q := by
  obtain ⟨U,hu⟩ := powersetCard_nonempty.mpr hq
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
  have t := total (hd.mono_right sub) (show s ≤ U.card by omega)
  rw [sz] at t
  exact t

theorem weight_less (p : Frame m r M T) (hs : s ≤ q) (hq : q ≤ T.card) :
    weight 1 s m (chance s (m-1) q) = 1-avoid s (m-1) q := by
  obtain ⟨i,hi⟩ := mark_ne p
  have t := weight_one (p.order.disjoint.mono_left (erase_subset i M)) hs hq
  rw [card_erase_of_mem hi,p.size] at t
  refine Eq.trans ?_ t
  symm
  unfold weight
  apply sum_subset
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj hn
    rw [mem_Icc] at hj hn
    simp [chance,Nat.choose_eq_zero_of_lt (by omega : m-1 < j)]

theorem shift_total (p : Frame m r M T) (hs : s ≤ r) :
    weight 1 s m (shift m r s T) =
      (avoid s (m-1) (T.card-r+1)-avoid s m (T.card-r))/xParam m := by
  have hr := p.hr
  have tr := p.room
  have t := weight_one p.order.disjoint (show s ≤ T.card-r by omega) (by omega)
  rw [p.size] at t
  have u := weight_less p (show s ≤ T.card-r+1 by omega) (by omega)
  unfold weight shift at *
  rw [← sum_div,sum_sub_distrib,t,u]
  ring

theorem shift_order (p : Frame m r M T) (hs : s ≤ r) (e : i ≤ j) (hj : j ≤ min s m) :
    shift m r s T i * chance s m T.card j ≤ chance s m T.card i * shift m r s T j := by
  have v := dropping p hs e hj
  have a := chance_order (Nat.sub_le T.card r) s m e
  rw [shift,shift,div_mul_eq_mul_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (x_pos p.hm).le
  linarith only [v,a]

theorem cost_order (p : Frame m r M T) (hs : s ≤ r) {f : Row n → ℝ}
    (dec : Decreasing f) (a : ℕ) :
    paid a s M f T (shift m r s T) * weight a s m (chance s m T.card) ≤
    paid a s M f T (chance s m T.card) * weight a s m (shift m r s T) := by
  have ht := p.room
  unfold paid
  rw [p.size]
  exact opposite _ _ _ (fun j => block s j M (fun X => 1-f X) T)
    (fun _ _ _ hj e => shift_order p hs e (mem_Icc.mp hj).2)
    (fun _ _ _ hj e => monotone_failure p.order dec (by omega) e
      (by rw [p.size]; exact (mem_Icc.mp hj).2))

#print axioms paid_nn
#print axioms paid_marginal
#print axioms split_weight
#print axioms split_paid
#print axioms weight_less
#print axioms shift_total
#print axioms shift_order
#print axioms cost_order
end Erdos1020.Slice.Traces.Outer
