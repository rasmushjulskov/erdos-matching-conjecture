import Erdos1020General.ShiftOrientation

/-! Reverse a shift of a full star. The spare point needed for connectivity
may come from the number of rows or the unused ground set. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r : ℕ} {F : Family n} {a : Finset (Fin n)} {i j : Fin n}

theorem reverse_star (hk : 2 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) (room : 2*(r-1) < n-k)
    (u : ∀ X ∈ F, X.card = r) (free : ¬ F.HasHypergraphMatching k)
    (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a) (out : insert i (a.erase j) ∉ F)
    (g : IsStar k r (𝓒 {i} {j} F)) : IsStar k r F := by
  refine Covered.full ?_ u (g.card.ge.trans (UV.card_compression _ _ _).le)
  obtain ⟨C,c,all⟩ := g
  obtain ⟨gone,now⟩ := was_moved ha hj hi out
  have off : Disjoint a C := by_contra fun h => gone ((all _).mpr ⟨u _ ha,h⟩)
  have ic : i ∈ C := by
    by_contra no
    exact ((all _).mp now).2
      (disjoint_insert_left.mpr ⟨no,off.mono_left (erase_subset _ _)⟩)
  have jc := disjoint_left.mp off hj
  let S := C.erase i
  have cs : S.card = k-2 := by unfold S; rw [card_erase_of_mem ic,c]; omega
  have js : j ∉ S := fun h => jc (mem_of_mem_erase h)
  let W := (insert j C)ᶜ
  have cw : 2*(r-1) < W.card := by
    unfold W
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem jc,c]
    omega
  have iw : i ∉ W := fun m => mem_compl.mp m (mem_insert_of_mem ic)
  have jw : j ∉ W := fun m => mem_compl.mp m (mem_insert_self _ _)
  have sa : a.erase j ⊆ W := subset_compl_iff_disjoint_left.mpr
    (disjoint_insert_left.mpr ⟨notMem_erase _ _,off.symm.mono_right (erase_subset _ _)⟩)
  have each (X : Finset (Fin n)) (sx : X ⊆ W) (cx : X.card = r-1) :
      insert i X ∈ 𝓒 {i} {j} F := by
    apply (all _).mpr
    exact ⟨by rw [card_insert_of_notMem (fun m => iw (sx m)),cx]; omega,
      fun h => disjoint_left.mp h (mem_insert_self _ _) ic⟩
  have conflict : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = r-1 → Y.card = r-1 →
      Disjoint X Y → insert i X ∈ F → insert j Y ∈ F → False := by
    intro X Y sx sy _ _ d mx my
    have ne : i ≠ j := fun e => hi (e ▸ hj)
    have dis := disjoint_pair ne iw jw sx sy d
    let U := (insert i X ∪ insert j Y)ᶜ
    have dx := (disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp sx)).2
    have dy := (disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp sy)).2
    have su : S ⊆ U := subset_compl_iff_disjoint_left.mpr (disjoint_union_left.mpr
      ⟨disjoint_insert_left.mpr ⟨notMem_erase _ _,dx.symm.mono_right (erase_subset _ _)⟩,
       disjoint_insert_left.mpr ⟨js,dy.symm.mono_right (erase_subset _ _)⟩⟩)
    have cap : S.card*r ≤ U.card := by
      unfold U
      rw [cs,Nat.sub_mul,card_compl,Fintype.card_fin,card_union_of_disjoint dis,u _ mx,u _ my]
      omega
    apply free
    rw [show k = S.card+1+1 by omega]
    apply matching_insert mx ⟨i,mem_insert_self _ _⟩
    apply matching_insert (mem_filter.mpr ⟨my,dis.symm⟩) ⟨j,mem_insert_self _ _⟩
    apply pack hr su cap
    intro z sz cz hit
    obtain ⟨p,q⟩ := disjoint_union_left.mp (subset_compl_iff_disjoint_left.mp sz)
    have m := (all z).mpr ⟨cz,fun h => hit (h.mono_right (erase_subset _ _))⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨retained m (disjoint_left.mp p (mem_insert_self _ _)),
      p.symm⟩,q.symm⟩
  refine ⟨insert j S,by rw [card_insert_of_notMem js,cs]; omega,?_⟩
  intro b hb miss
  obtain ⟨jb,ds⟩ := disjoint_insert_right.mp miss
  have ib : i ∈ b := by
    by_contra no
    have hit := ((all b).mp (unchanged (i := i) hb jb)).2
    exact hit (by simpa [S,insert_erase ic] using
      (disjoint_insert_right.mpr ⟨no,ds⟩ : Disjoint b (insert i S)))
  have sb : b.erase i ⊆ W := by
    apply subset_compl_iff_disjoint_left.mpr
    refine disjoint_insert_left.mpr ⟨fun h => jb (mem_of_mem_erase h),?_⟩
    apply disjoint_left.mpr
    intro x hx he
    exact disjoint_left.mp ds (mem_of_mem_erase he) (mem_erase.mpr ⟨(mem_erase.mp he).1,hx⟩)
  exact orientation cw iw each conflict sa (by rw [card_erase_of_mem hj,u _ ha]) out
    sb (by rw [card_erase_of_mem ib,u _ hb]) (by rwa [insert_erase ib])

#print axioms reverse_star
end Erdos1020.Rigidity
