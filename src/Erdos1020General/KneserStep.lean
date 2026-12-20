import Erdos1020General.ChordEquality

/-! Connectivity and packing used in both reverse shifts. The packing
argument follows SliceShifting, specialized to the present dependencies. -/

namespace Erdos1020.Rigidity
open Finset
variable {k n r t : ℕ} {F : Family n} {a T W : Finset (Fin n)}

/-- In a ground set of size more than 2t, a property of t-sets
closed under taking disjoint neighbours is constant. -/
theorem kneser (hw : 2*t < W.card) {P : Finset (Fin n) → Prop}
    (step : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = t → Y.card = t →
      Disjoint X Y → P X → P Y)
    {A B : Finset (Fin n)} (a : A ⊆ W) (b : B ⊆ W) (ca : A.card = t)
    (cb : B.card = t) (ha : P A) : P B := by
  classical
  let L := (W.powersetCard t).filter P
  obtain ⟨X,hx,best⟩ := L.exists_min_image (fun x => (x \ B).card)
    ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a,ca⟩,ha⟩⟩
  obtain ⟨mx,px⟩ := mem_filter.mp hx
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp mx
  by_cases e : X = B
  · exact e ▸ px
  obtain ⟨x,xx,xb⟩ := not_subset.mp (show ¬ X ⊆ B from
    fun h => e (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y,yb,yx⟩ := not_subset.mp (show ¬ B ⊆ X from
    fun h => e (eq_of_subset_of_card_le h (by omega)).symm)
  have sw : insert y X ⊆ W := insert_subset (b yb) sub
  have room : t ≤ (W \ insert y X).card := by
    rw [card_sdiff_of_subset sw,card_insert_of_notMem yx,sz]
    omega
  obtain ⟨Z,hz,cz⟩ := exists_subset_card_eq room
  obtain ⟨zw,off⟩ := subset_sdiff.mp hz
  have pz := step X Z sub zw sz cz (off.symm.mono_left (subset_insert _ _)) px
  let Y := insert y (X.erase x)
  have sy : Y ⊆ insert y X := insert_subset_insert y (erase_subset _ _)
  have cy : Y.card = t := by
    unfold Y
    rw [card_insert_of_notMem (fun m => yx (mem_of_mem_erase m)),card_erase_add_one xx,sz]
  have py := step Z Y zw (sy.trans sw) cz cy (off.mono_right sy) pz
  have minimal := best Y (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sy.trans sw,cy⟩,py⟩)
  have dec : Y \ B ⊆ (X \ B).erase x := by
    intro z hz
    obtain ⟨zy,zb⟩ := mem_sdiff.mp hz
    obtain ⟨zx,zX⟩ := mem_erase.mp ((mem_insert.mp zy).resolve_left (fun h => zb (h.symm ▸ yb)))
    exact mem_erase.mpr ⟨zx,mem_sdiff.mpr ⟨zX,zb⟩⟩
  exact ((card_erase_lt_of_mem (mem_sdiff.mpr ⟨xx,xb⟩)).not_ge
    (minimal.trans (card_le_card dec))).elim

theorem matching_insert (ha : a ∈ F) (pos : a.Nonempty)
    (h : (F.filter fun b => Disjoint b a).HasHypergraphMatching k) :
    F.HasHypergraphMatching (k+1) := by
  obtain ⟨M, sub, num, pair⟩ := h
  have off : ∀ b ∈ M, Disjoint b a := fun _ m => (mem_filter.mp (sub m)).2
  have out : a ∉ M := fun m => pos.elim (fun _ hx => disjoint_left.mp (off _ m) hx hx)
  refine ⟨insert a M, insert_subset ha (sub.trans (filter_subset _ _)),
    by rw [card_insert_of_notMem out, num], ?_⟩
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl | mx <;> rcases mem_insert.mp hy with rfl | my
  · exact (ne rfl).elim
  · exact (off _ my).symm
  · exact off _ mx
  exact pair mx my ne

theorem pack (hr : 1 ≤ r) {U : Finset (Fin n)} (sub : T ⊆ U)
    (room : T.card * r ≤ U.card)
    (full : ∀ a ⊆ U, a.card = r → ¬ Disjoint a T → a ∈ F) :
    F.HasHypergraphMatching T.card := by
  induction T using Finset.induction_on generalizing U F with
  | empty => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | @insert x T out ih =>
    rw [card_insert_of_notMem out] at room ⊢
    rw [Nat.succ_mul] at room
    obtain ⟨hx, st⟩ := insert_subset_iff.mp sub
    have cap : T.card ≤ T.card*r := by simpa using Nat.mul_le_mul_left T.card hr
    obtain ⟨a, xa, au, ca⟩ := exists_subsuperset_card_eq
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx, out⟩))
      (by simpa using hr : ({x} : Finset (Fin n)).card ≤ r)
      (by rw [card_sdiff_of_subset st]; omega : r ≤ (U \ T).card)
    have m := singleton_subset_iff.mp xa
    obtain ⟨su, d⟩ := subset_sdiff.mp au
    apply matching_insert (full a su ca (fun h => disjoint_left.mp h m (mem_insert_self _ _))) ⟨x,m⟩
    refine ih (U := U \ a) (subset_sdiff.mpr ⟨st,d.symm⟩)
      (by rw [card_sdiff_of_subset su, ca]; omega) ?_
    intro b sb cb hit
    obtain ⟨s, dis⟩ := subset_sdiff.mp sb
    exact mem_filter.mpr ⟨full _ s cb (fun h => hit (h.mono_right (subset_insert _ _))), dis⟩

#print axioms kneser
#print axioms pack
end Erdos1020.Rigidity
