import Erdos1020General.TraceShift

/-! The failure function evaluated on exterior rows, before and after
deleting one of these rows. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s p i r : ℕ} {M T : Row n} {f : Row n → ℝ}

def loss (s p : ℕ) (M : Row n) (f : Row n → ℝ) :=
  hits s p M (fun X => 1-f X)

theorem block_range (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (M T : Row n) (s i : ℕ) :
    0 ≤ block s i M (fun X => 1-f X) T ∧ block s i M (fun X => 1-f X) T ≤ 1 :=
  avg_range fun A _ => avg_range fun B _ =>
    ⟨sub_nonneg.mpr (h (A ∪ B)).2,sub_le_self _ (h (A ∪ B)).1⟩

theorem loss_nn (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (M T : Row n) (s p : ℕ) :
    0 ≤ loss s p M f T := by
  unfold loss hits
  exact sum_nonneg fun i _ => mul_nonneg (chance_nn _ _ _ _) (block_range h M T s i).1

theorem loss_cap (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hd : Disjoint M T)
    (hs : s ≤ p) (hp : p ≤ T.card) (X : Row n) :
    loss s p M f X ≤ 1-avoid s M.card p := by
  obtain ⟨U,hu⟩ := powersetCard_nonempty.mpr hp
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
  have t := total (hd.mono_right sub) (show s ≤ U.card by omega)
  rw [sz] at t
  rw [← t,loss,hits]
  exact sum_le_sum fun i _ =>
    mul_le_of_le_one_right (chance_nn _ _ _ _) (block_range h M X s i).2

theorem singleton_cost (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hm : 1 ≤ M.card)
    (hs : 1 ≤ s) (T : Row n) :
    chance s M.card T.card 1*block s 1 M (fun X => 1-f X) T ≤ loss s T.card M f T :=
  single_le_sum (f := fun i => chance s M.card T.card i * block s i M (fun X => 1-f X) T)
    (fun i _ => mul_nonneg (chance_nn _ _ _ _) (block_range h M T s i).1)
    (mem_Icc.mpr ⟨le_rfl,le_min hs hm⟩)

theorem loss_eq (hd : Disjoint M T) (hs : s ≤ T.card) (f : Row n → ℝ) :
    loss s T.card M f T = (1-avoid s M.card T.card) +
      avoid s M.card T.card * avg (layer s T) f - avg (layer s (M ∪ T)) f := by
  have a := sampling hd s (fun X => 1-f X)
  have size := card_le_card (subset_union_right (s₁ := M) (s₂ := T))
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr (hs.trans size)),
    avg_const (powersetCard_nonempty.mpr hs)] at a
  unfold loss
  linarith only [a]

theorem off_loss (hd : Disjoint M T) {X : Row n} (hx : X ∈ layer r T)
    (hs : s ≤ r) (ht : 2*r ≤ T.card) (f : Row n → ℝ) :
    K r T (loss s (T.card-r) M f) X =
      1-avoid s M.card (T.card-r) + avoid s M.card (T.card-r)*K s T f X -
        K s (M ∪ T) f X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have size : (T \ X).card = T.card-r := by rw [card_sdiff_of_subset sub,sz]
  have e : (M ∪ T) \ X = M ∪ (T \ X) := by
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (hd.mono_right sub)]
  have l := loss_eq (hd.mono_right (show T \ X ⊆ T from sdiff_subset))
    (s := s) (by omega) f
  rw [size] at l
  unfold K
  rw [e,loss,hits_marginal hs (show r ≤ (T \ X).card by omega)]
  exact l

#print axioms loss_cap
#print axioms singleton_cost
#print axioms off_loss
end Erdos1020.Slice.Traces
