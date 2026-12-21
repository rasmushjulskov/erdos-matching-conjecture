import Erdos1020General.MarkLast

/-! Off an exterior label the baseline is the selector miss with all
ordinary marks accepted and the exterior role absent. Removing it
leaves exactly the same secant as for the main selector. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q m d s t : ℕ} {M T X : Row n} {i j : Fin n} {G : Family n} {f : Row n → ℝ}

theorem Last.sharp (l : Last M j) (dec : Decreasing f) (off : Disjoint M X)
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y)
    (hm : 2 ≤ M.card) (room : M.card+X.card ≤ q) (hi : i ∉ M)
    (all : insert i X ∈ G → ∀ u ∈ M, insert u X ∈ G) :
    let b := endpoint q X.card M.card
    exclude q (insert i M) G X + b*f (insert i X) ≤
      b+lineCost M.card b (endpoint q X.card (M.card-1)) (failed M f X) (worst j f X) := by
  dsimp only
  have b0 : 0 ≤ endpoint q X.card M.card := by unfold endpoint; positivity
  have up := endpoint_le q X.card (M.card-1)
  have ok := line_nonneg hm (endpoint_mono (Nat.sub_le M.card 1) q X.card) up
    (sub_nonneg.mpr (rf _).2) (l.amount rf X)
  rw [exclude,card_insert_of_notMem hi]
  by_cases hit : insert i X ∈ G
  · have eq : accepts (insert i M) G X = insert i M := by
      refine filter_true_of_mem fun u h => ?_
      rcases mem_insert.mp h with rfl|a
      · exact hit
      exact all hit u a
    rw [eq,card_insert_of_notMem hi,response,ite_eq_left rfl,zero_add]
    exact (mul_le_of_le_one_right b0 (rf _).2).trans (le_add_of_nonneg_right ok)
  have eq : accepts (insert i M) G X = accepts M G X := by simp [accepts,filter_insert,hit]
  have z : f (insert i X) = 0 := le_antisymm (by simpa [ind,hit] using df (insert i X)) (rf _).1
  rw [eq,z,mul_zero,add_zero]
  have size : (accepts M G X).card ≤ M.card := card_filter_le _ _
  rcases size.eq_or_lt with h|h
  · rw [h,response_eq (Nat.lt_succ_self _) room]
    exact le_add_of_nonneg_right ok
  have u := secant_strict hm (by omega : M.card-1+X.card ≤ q)
    (by omega : M.card-1 < M.card+1) (Or.inl rfl : 1=1 ∨ 1=2) h
  simp only [pow_one] at u
  rw [l.full dec off rf df h]
  exact line_lower hm up (failure_count (by omega) df X) u _

theorem Last.sharp_mean (l : Last M j) (dec : Decreasing f) (dg : Decreasing (ind G))
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y) (hm : 2 ≤ M.card)
    (room : M.card+(s-1) ≤ (T.erase i).card) (ord : Earlier M T) (hi : i ∈ T) :
    let b := endpoint (T.erase i).card (s-1) M.card
    let z := endpoint (T.erase i).card (s-1) (M.card-1)
    avg (layer (s-1) (T.erase i)) (exclude (T.erase i).card (insert i M) G) +
      b*link s f T i ≤ b+lineCost M.card b z (single s M f (T.erase i))
        (lastCost s j f (T.erase i)) := by
  have ne := powersetCard_nonempty.mpr (show s-1 ≤ (T.erase i).card by omega)
  have off : i ∉ M := disjoint_right.mp ord.disjoint hi
  dsimp only
  rw [link,single_mean,lastCost,← mean_line,← avg_mul_left,← avg_add]
  conv_rhs => lhs; rw [← avg_const ne (endpoint (T.erase i).card (s-1) M.card)]
  rw [← avg_add]
  refine avg_mono fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have sep := ord.disjoint.mono_right (sub.trans (erase_subset _ _))
  have ok : insert i X ∈ G → ∀ u ∈ M, insert u X ∈ G := by
    intro hit u hu
    have x : i ∉ X := fun a => notMem_erase i T (sub a)
    by_contra miss
    have e := dg.compare (ord u hu i hi) (disjoint_left.mp sep hu) x
    norm_num [ind,hit,miss] at e
  simpa only [sz] using l.sharp dec sep rf df hm
    (by omega : M.card+X.card ≤ (T.erase i).card) off ok

#print axioms Last.sharp
#print axioms Last.sharp_mean
end Erdos1020.Slice.Traces
