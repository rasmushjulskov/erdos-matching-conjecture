import Erdos1020General.ChordFirstIdentity
import Erdos1020General.GraphRigidity

/-! A common real-valued hypothesis for an equality pair and a trimmed
violation. A strict predecessor of a row of positive weight has weight one. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G L : Family n} {H : Row n → ℝ}

structure OnLine (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop
    extends Pair k r G H where
  saturated : ∀ Y, 0 < H Y → ∀ i j, i < j → j ∈ Y → i ∉ Y → H (insert i (Y.erase j)) = 1
  balance : Score k r (mean r (ind G)) (mean (r-1) H) = upWeight k r

def Classifies (k r : ℕ) : Prop :=
  ∀ (G : Family (k*r-1)) (H : Row (k*r-1) → ℝ), OnLine k r G H →
    G = Twin.layer (k*r-1) r ∨ IsStar k r G

theorem on_line_iff (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (u v : ℝ) :
    Score k r (u / n.choose r) (v / n.choose (r-1)) = upWeight k r ↔
    u * Twin.star n (k-1) (r-1) + v * (n-(k-1)).choose r =
      (n.choose r : ℝ) * Twin.star n (k-1) (r-1) := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr)
  have size := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have a : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos size
  have b : (0:ℝ) < n.choose (r-1) := by
    exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
  rw [Score,up_eq hk hr,lowWeight,← mul_right_inj' pos.ne',
    mul_add,← mul_assoc,← mul_assoc _ (_ / (target _ _ + failure _ _)),
    mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
  unfold target failure
  rw [← pop]
  field_simp

theorem mean_sum (s : ℕ) (q : Row n → ℝ) :
    mean s q = (∑ Y ∈ Twin.layer n s, q Y) / (n.choose s : ℝ) := by
  simp only [mean,avg,space,layer,Twin.layer,card_powersetCard,card_univ,Fintype.card_fin]

theorem count_sum (u : ∀ X ∈ G, X.card = r) :
    ∑ X ∈ Twin.layer n r, ind G X = (G.card : ℝ) := by
  have sub : G ⊆ Twin.layer n r := fun _ h => Twin.in_layer.mpr (u _ h)
  rw [← sum_subset sub (fun X _ hx => by simp [ind,hx])]
  rw [sum_congr rfl (fun X hx => show ind G X = 1 by simp [ind,hx])]
  simp

theorem balance_iff (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (ug : ∀ X ∈ G, X.card = r) (H : Row n → ℝ) :
    Score k r (mean r (ind G)) (mean (r-1) H) = upWeight k r ↔
      (G.card:ℝ) * Twin.star n (k-1) (r-1) +
        (∑ Y ∈ Twin.layer n (r-1), H Y) * (n-(k-1)).choose r =
        (n.choose r : ℝ) * Twin.star n (k-1) (r-1) := by
  rw [mean_sum, count_sum ug, mean_sum, on_line_iff hk hr pop]

theorem OnLine.actual (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = r)
    (sl : IsLeftShifted L) (sub : L ⊆ Twin.eligible k r G)
    (eq : G.card * Twin.star n (k-1) (r-1) + L.card * (n-(k-1)).choose r =
      n.choose r * Twin.star n (k-1) (r-1)) : OnLine k r G (ind L) := by
  classical
  refine ⟨Pair.actual sh ug sl sub,?_,?_⟩
  · intro Y hy i j lt hj hi
    have m : Y ∈ L := by by_contra e; simp [ind,e] at hy
    simp [ind,sl _ _ lt Y m hj hi]
  have ul : ∀ X ∈ L, X.card = r-1 := fun _ h => Twin.in_layer.mp (mem_filter.mp (sub h)).1
  rw [balance_iff hk hr pop ug, count_sum ul]
  exact_mod_cast eq

theorem OnLine.cut (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) (c : ChordCut k r n) :
    OnLine k r c.G (fun Y => (c.weight Y : ℝ)) := by
  refine ⟨Pair.cut c,?_,?_⟩
  · intro Y hy i j lt hj hi
    have a := c.strict_predecessor (by exact_mod_cast hy) lt hj hi
    exact_mod_cast a
  rw [balance_iff hk hr pop c.uniform]
  have eq := c.balanced
  rw [← c.mass] at eq
  exact_mod_cast eq

#print axioms OnLine.cut
#print axioms OnLine.actual
end Erdos1020.Slice
