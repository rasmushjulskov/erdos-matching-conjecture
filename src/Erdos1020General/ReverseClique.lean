import Erdos1020General.ReverseStar

/-! Colour the tails on the clique minus one vertex. Any two disjoint
tails with opposite orientations leave exactly enough points for the
remaining rows. This works also at the tie between the two bounds. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r q : ℕ} {F : Family n} {a : Finset (Fin n)} {i j : Fin n}

theorem Clique.card (h : Clique q r F) : F.card = q.choose r := by
  obtain ⟨S,sz,g⟩ := h
  have eq : F = S.powersetCard r := by ext a; rw [g,mem_powersetCard]
  rw [eq,card_powersetCard,sz]

theorem reverse_clique (hk : 3 ≤ k) (hr : 1 ≤ r)
    (u : ∀ X ∈ F, X.card = r) (free : ¬ F.HasHypergraphMatching k)
    (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a) (out : insert i (a.erase j) ∉ F)
    (g : Clique (k*r-1) r (𝓒 {i} {j} F)) : Clique (k*r-1) r F := by
  have total : F.card = (k*r-1).choose r := by rw [← UV.card_compression {i} {j} F,g.card]
  obtain ⟨C,c,all⟩ := g
  obtain ⟨gone,now⟩ := was_moved ha hj hi out
  obtain ⟨ic,ac⟩ := insert_subset_iff.mp ((all _).mp now).1
  have jc : j ∉ C := fun h => gone ((all _).mpr ⟨by
    simpa [insert_erase hj] using insert_subset h ac,u _ ha⟩)
  let W := C.erase i
  have iw : i ∉ W := notMem_erase _ _
  have jw : j ∉ W := fun m => jc (mem_of_mem_erase m)
  have cw : W.card = k*r-2 := by unfold W; rw [card_erase_of_mem ic,c]; omega
  have bound : 3*r ≤ k*r := Nat.mul_le_mul_right _ hk
  have room : 2*(r-1) < W.card := by omega
  have sa : a.erase j ⊆ W :=
    fun _ m => mem_erase.mpr ⟨fun h => hi (h ▸ mem_of_mem_erase m),ac m⟩
  have each (X : Finset (Fin n)) (sx : X ⊆ W) (cx : X.card = r-1) :
      insert i X ∈ 𝓒 {i} {j} F :=
    (all _).mpr ⟨insert_subset ic (sx.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (fun m => iw (sx m)),cx]; omega⟩
  have conflict : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = r-1 → Y.card = r-1 →
      Disjoint X Y → insert i X ∈ F → insert j Y ∈ F → False := by
    intro X Y sx sy cx cy d mx my
    have ne : i ≠ j := fun e => hi (e ▸ hj)
    have dis := disjoint_pair ne iw jw sx sy d
    let U := W \ (X ∪ Y)
    have cap : U.card = (k-2)*r := by
      unfold U
      rw [card_sdiff_of_subset (union_subset sx sy),card_union_of_disjoint d,cx,cy,cw,Nat.sub_mul]
      omega
    obtain ⟨S,su,cs⟩ := exists_subset_card_eq
      (show k-2 ≤ U.card by rw [cap]; simpa using Nat.mul_le_mul_left (k-2) hr)
    apply free
    rw [show k = S.card+1+1 by omega]
    apply matching_insert mx ⟨i,mem_insert_self _ _⟩
    apply matching_insert (mem_filter.mpr ⟨my,dis.symm⟩) ⟨j,mem_insert_self _ _⟩
    apply pack hr su (by rw [cs,cap])
    intro z sz cz _
    obtain ⟨zw,off⟩ := subset_sdiff.mp sz
    obtain ⟨dx,dy⟩ := disjoint_union_right.mp off
    have iz : i ∉ z := fun h => iw (zw h)
    have jz : j ∉ z := fun h => jw (zw h)
    have m := (all z).mpr ⟨zw.trans (erase_subset _ _),cz⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨retained m iz,disjoint_insert_right.mpr ⟨iz,dx⟩⟩,
      disjoint_insert_right.mpr ⟨jz,dy⟩⟩
  have count : (insert j W).card = k*r-1 := by rw [card_insert_of_notMem jw,cw]; omega
  have sub : F ⊆ (insert j W).powersetCard r := by
    intro b hb
    refine mem_powersetCard.mpr ⟨?_,u _ hb⟩
    by_cases h : j ∈ b
    · by_cases ib : i ∈ b
      · have m : b ∈ 𝓒 {i} {j} F := UV.mem_compression.mpr (.inl
          ⟨hb,by rwa [UV.compress,ite_eq_right (fun p => disjoint_singleton_left.mp p.1 ib)]⟩)
        exact (jc (((all b).mp m).1 h)).elim
      have m := UV.compress_mem_compression (u := {i}) (v := {j}) hb
      rw [slide h ib] at m
      have tail := (insert_subset_iff.mp ((all _).mp m).1).2
      have sub : b.erase j ⊆ W :=
        fun _ v => mem_erase.mpr ⟨fun e => ib (e ▸ mem_of_mem_erase v),tail v⟩
      simpa [insert_erase h] using insert_subset_insert j sub
    have bc := ((all b).mp (unchanged hb h)).1
    have ib : i ∉ b := by
      intro m
      have sb : b.erase i ⊆ W := fun _ v => mem_erase.mpr
        ⟨(mem_erase.mp v).1,bc (mem_of_mem_erase v)⟩
      exact orientation room iw each conflict sa (by rw [card_erase_of_mem hj,u _ ha]) out
        sb (by rw [card_erase_of_mem m,u _ hb]) (by rwa [insert_erase m])
    exact fun x hx => mem_insert_of_mem (mem_erase.mpr ⟨fun e => ib (e ▸ hx),bc hx⟩)
  have eq := eq_of_subset_of_card_le sub (by rw [card_powersetCard,count,total])
  exact ⟨insert j W,count,fun X => by rw [eq,mem_powersetCard]⟩

#print axioms reverse_clique
end Erdos1020.Rigidity
