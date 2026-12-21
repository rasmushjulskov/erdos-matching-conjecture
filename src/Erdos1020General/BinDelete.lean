import Erdos1020General.AnchorBand

/-! Conditional incidence when the upper row has zero or one mark.
The test function may refer to both members of the nested pair. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s r : ℕ} {M T X : Row n} {i : Fin n}

theorem inside_pair (hs : 1 ≤ s) (ht : s ≤ T.card) (f : Row n → Row n → ℝ) :
    avg (layer s T) (fun X => avg (layer (s-1) X) (f X)) =
      avg (layer (s-1) T) (fun Y => avg (T \ Y) (fun j => f (insert j Y) Y)) := by
  have a : T.card-s+s = T.card := Nat.sub_add_cancel ht
  have e := avg_disj_comm T (T.card-s) (s-1) (fun C Y => f (T \ C) Y)
  rw [← complement a (fun X => avg (layer (s-1) X) (f X)),e]
  refine avg_congr fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have cap : 1 + (T.card-s) = (T \ Y).card := by
    rw [card_sdiff_of_subset sub,sz]; omega
  rw [← complement cap,layer,powersetCard_one,K5M2.avg_map]
  refine avg_congr fun j hj => ?_
  have h := (mem_sdiff.mp hj).1
  have z : T \ ((T \ Y) \ {j}) = insert j Y := by
    ext x
    simp only [mem_sdiff,mem_singleton,mem_insert]
    by_cases v : x ∈ T
    · tauto
    have u : x ≠ j := by rintro rfl; contradiction
    have w : x ∉ Y := fun b => v (sub b)
    tauto
  exact congrArg (fun Z => f Z Y) z

theorem delete_mark (hr : 2 ≤ r) (sz : X.card = r-1) (off : i ∉ X) (f : Row n → ℝ) :
    avg (layer (r-1) (insert i X)) f =
      (1/(r:ℝ))*f X + (1-1/(r:ℝ))*avg (layer (r-1-1) X) (fun Y => f (insert i Y)) := by
  rw [delete_avg (by omega : 1 ≤ r) (by rw [card_insert_of_notMem off,sz]; omega),
    delete_avg (by omega) sz,sum_insert off,erase_insert off]
  have e : (∑ j ∈ X, f ((insert i X).erase j)) = ∑ j ∈ X, f (insert i (X.erase j)) := by
    refine sum_congr rfl fun j hj => ?_
    have ne : j ≠ i := by rintro rfl; contradiction
    rw [erase_insert_of_ne ne.symm]
  have h : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [e,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  field_simp

theorem single_pair (hr : 2 ≤ r) (ht : r-1 ≤ T.card) (hd : Disjoint M T)
    (f : Fin n → Row n → Row n → ℝ) :
    withMark r M T (fun i X => avg (layer (r-1) X) (f i X)) =
      (1/(r:ℝ))*avg M (fun i => avg (layer (r-1) T) (fun Y => f i (insert i Y) Y)) +
      (1-1/(r:ℝ))*avg M (fun i => avg (layer (r-1-1) T)
        (fun Y => avg (T \ Y) (fun j => f i (insert j (insert i Y)) (insert i Y)))) := by
  rw [withMark,← avg_mul_left,← avg_mul_left,← avg_add]
  refine avg_congr fun i hi => ?_
  have h := inside_pair (by omega : 1 ≤ r-1) ht (fun X Y => f i (insert i X) (insert i Y))
  simp_rw [insert_comm i] at h
  rw [← h,← avg_mul_left,← avg_mul_left,← avg_add]
  refine avg_congr fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  exact delete_mark hr sz (disjoint_left.mp (hd.mono_right sub) hi) _

#print axioms inside_pair
#print axioms delete_mark
#print axioms single_pair
end Erdos1020.Slice.Traces
