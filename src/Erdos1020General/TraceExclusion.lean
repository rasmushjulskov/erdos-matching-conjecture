import Erdos1020General.TraceRoles

/-! The exact averaged selector exclusion inequality on an arbitrary
set of named roles and an arbitrary remaining ordinary population. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q k t d : ℕ} {G L : Family n} {M T : Row n}
  {c : Fin k ↪ Fin n} {e : Fin q ↪ Fin n}

def accepts (M : Row n) (G : Family n) (X : Row n) :=
  M.filter (fun i => insert i X ∈ G)

def response (q k j a : ℕ) : ℝ :=
  if a = k then 0 else ((q-j).choose a:ℝ) / q.choose a

def exclude (q : ℕ) (M : Row n) (G : Family n) (X : Row n) :=
  response q M.card X.card (accepts M G X).card

theorem avg_price (hk : 2 ≤ k) (ht : 2 ≤ d+1) (pop : q = k*(d+1)-1)
    {A : Selector.Roles q k} (a : Selector.AverageBound q k d A) :
    lowWeight k (d+1) ≤ Score k (d+1)
      (mean (d+1) (fun X => (Selector.miss A false X : ℝ)))
      (mean d (fun X => (Selector.miss A true X : ℝ))) := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k (d+1)) (failure_pos hk ht)
  have size := (ChordCut.room hk ht pop).trans (Nat.sub_le _ _)
  have u : (0:ℝ) < q.choose (d+1) := by exact_mod_cast Nat.choose_pos size
  have v : (0:ℝ) < q.choose d := by exact_mod_cast Nat.choose_pos (show d ≤ q by omega)
  unfold Selector.AverageBound at a
  have b := (Rat.cast_le (K := ℝ)).mpr a
  push_cast at b
  rw [Score,mean_sum,mean_sum,up_eq hk ht,lowWeight]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_add, ← mul_assoc, ← mul_assoc _ (_ / (target _ _ + failure _ _)),
    mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
  unfold target failure
  rw [← pop,Nat.add_sub_cancel]
  field_simp
  linarith only [b]

theorem good_map (im : univ.map c = M) (b : Bool) (X : Row q) :
    (Selector.good (roles c e G L) b X).map c =
      accepts M (if b then L else G) (X.map e) := by
  classical
  rw [← im]
  ext i
  simp only [Selector.good,accepts,mem_filter,mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨j,h,rfl⟩
    refine ⟨⟨j,rfl⟩,?_⟩
    cases b <;> simpa [rowAt] using h
  rintro ⟨⟨j,rfl⟩,h⟩
  refine ⟨j,?_,rfl⟩
  cases b <;> simpa [rowAt] using h

theorem mean_miss (im : univ.map c = M) (em : univ.map e = T)
    (G L : Family n) (b : Bool) (s : ℕ) :
    mean s (fun X => (Selector.miss (roles c e G L) b X : ℝ)) =
      avg (layer s T) (exclude q M (if b then L else G)) := by
  have size : M.card = k := by rw [← im,card_map,card_univ,Fintype.card_fin]
  rw [← mean_pull em]
  refine avg_congr fun X _ => ?_
  dsimp only [pull,exclude,response,Selector.miss]
  rw [size,← good_map im,card_map,card_map]
  split <;> push_cast <;> rfl

theorem selector (hk : 2 ≤ k) (ht : 2 ≤ t) (pop : T.card = k*t-1)
    (sz : M.card = k) (sep : Disjoint M T)
    (ls : LSStatement k t) (ins : Twin.Completes G L)
    (safe : ∀ Y ∈ L, Y ⊆ M ∪ T →
      ¬ (G.filter fun X => Disjoint X Y ∧ X ⊆ M ∪ T).HasHypergraphMatching (k-1)) :
    lowWeight k t ≤ Score k t
      (avg (layer t T) (exclude T.card M G)) (avg (layer (t-1) T) (exclude T.card M L)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  let c := (M.orderEmbOfFin sz).toEmbedding
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map c = M := map_orderEmbOfFin_univ _ _
  have em : univ.map e = T := map_orderEmbOfFin_univ _ _
  have s : Separate c e := fun i j eq =>
    disjoint_left.mp sep (image_mem im i) (eq.symm ▸ image_mem em j)
  have h : Safe c e G L := by
    unfold Safe territory
    rw [im,em]
    exact safe
  have room : k ≤ T.card := by have := Nat.mul_le_mul_left k ht; omega
  have add : T.card+1 = k*(d+1) := by
    rw [pop]
    exact Nat.sub_add_cancel (by omega : 1 ≤ k*d.succ)
  have a := Selector.average (by omega : 1 ≤ k) pop room ls
    (s.cross h add) (s.inserts ins)
  have b := avg_price hk ht pop a
  rw [mean_miss im em,mean_miss im em] at b
  exact b

#print axioms avg_price
#print axioms selector
end Erdos1020.Slice.Traces
