import Erdos1020General.SelectorBound
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin

/-! Count the injective assignments avoiding a fixed row in the
specified roles. The image of those roles has equal-size fibres. -/

namespace Erdos1020.Selector
open Finset
variable {q k : ℕ}

noncomputable def avoiding (I : Finset (Fin k)) (X : Finset (Fin q)) :
    Finset (Fin k ↪ Fin q) :=
  univ.filter fun z => Disjoint (I.map z) X

def ExactAvoidance (q k : ℕ) : Prop :=
  ∀ I : Finset (Fin k), ∀ X : Finset (Fin q),
    (avoiding I X).card * q.choose I.card =
       Fintype.card (Fin k ↪ Fin q) * (q-X.card).choose I.card

private lemma transport {S T : Finset (Fin q)} (e : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin q), S.map σ.toEmbedding = T := by
  let f := equivOfCardEq e
  obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair (fun i : S => i.val)
    (fun i : S => (f i).val) Subtype.val_injective (Subtype.val_injective.comp f.injective)
  refine ⟨σ,?_⟩
  ext i
  rw [mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change σ j ∈ T
    rw [show σ j = (f ⟨j,hj⟩).val from h ⟨j,hj⟩]
    exact (f ⟨j,hj⟩).property
  intro hi
  obtain ⟨j,rfl'⟩ := f.surjective ⟨i,hi⟩
  exact ⟨j.val,j.property,(h j).trans (congrArg Subtype.val rfl')⟩

private lemma constant_fibre (I : Finset (Fin k)) {S T : Finset (Fin q)}
    (e : S.card = T.card) :
    #{z : Fin k ↪ Fin q | I.map z = S} = #{z : Fin k ↪ Fin q | I.map z = T} := by
  obtain ⟨σ,rfl⟩ := transport e
  refine card_bij (fun z _ => z.trans σ.toEmbedding) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter,mem_univ,true_and] at hz ⊢
    rw [← map_map,hz]
  · intro z _ w _ h
    apply Function.Embedding.ext
    intro i
    exact σ.injective (congrArg (fun z : Fin k ↪ Fin q => z i) h)
  intro w hw
  have inv : (w.trans σ.symm.toEmbedding).trans σ.toEmbedding = w := by
    ext i
    simp
  refine ⟨w.trans σ.symm.toEmbedding,?_,inv⟩
  simp only [mem_filter,mem_univ,true_and] at hw ⊢
  apply map_injective σ.toEmbedding
  rwa [map_map,inv]

private lemma pool_card (I : Finset (Fin k)) (U : Finset (Fin q))
    {S : Finset (Fin q)} (sz : S.card = I.card) :
    #{z : Fin k ↪ Fin q | I.map z ⊆ U} =
      U.card.choose I.card * #{z : Fin k ↪ Fin q | I.map z = S} := by
  have maps : Set.MapsTo (fun z : Fin k ↪ Fin q => I.map z)
      ↑(univ.filter (fun z : Fin k ↪ Fin q => I.map z ⊆ U)) ↑(U.powersetCard I.card) := by
    intro z hz
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hz).2,card_map z⟩
  rw [card_eq_sum_card_fiberwise maps,← card_powersetCard]
  apply sum_const_nat
  intro T mem
  obtain ⟨sub,sz'⟩ := mem_powersetCard.mp mem
  rw [← constant_fibre I (sz'.trans sz.symm)]
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun e => ⟨e ▸ sub,e⟩⟩

theorem exact_avoidance (hk : k ≤ q) : ExactAvoidance q k := by
  intro I X
  have le : I.card ≤ (univ : Finset (Fin q)).card := by
    simpa using (card_le_univ I).trans (show Fintype.card (Fin k) ≤ q by simpa)
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq le
  have total := pool_card I univ sz
  simp at total
  have part := pool_card I Xᶜ sz
  simp only [subset_compl_iff_disjoint_right,card_compl,Fintype.card_fin] at part
  unfold avoiding
  rw [part,total]
  ac_rfl

#print axioms exact_avoidance
end Erdos1020.Selector
