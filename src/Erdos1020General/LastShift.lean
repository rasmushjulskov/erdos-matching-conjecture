import Erdos1020General.TwinSections

/-! Ordinary shifts retain both layers when insertion at a distinguished
last label holds. This is the form needed after selecting the roles. -/

namespace Erdos1020
open Finset
open scoped FinsetFamily

namespace LastShift
variable {n k r : ℕ} {F : Family n} {i j z a : Fin n} {X : Finset (Fin n)}

/-- Every accepted row containing z may exchange it for any unused point. -/
def Insertion (F : Family n) (z : Fin n) : Prop :=
  ∀ X ∈ F, z ∈ X → ∀ a, a ∉ X → insert a (X.erase z) ∈ F

def deletion (F : Family n) (z : Fin n) : Family n :=
  F.filter fun X => z ∉ X

def Statement (q k r : ℕ) : Prop :=
  ∀ F : Family (q+1), (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
    Insertion F (Fin.last q) → ∃ G : Family (q+1),
      IsLeftShifted G ∧ (∀ X ∈ G, X.card = r) ∧ ¬ G.HasHypergraphMatching k ∧
        ∀ t, (Twin.part G t).card = (Twin.part F t).card

private lemma replacement (hi : i ∉ X) (hj : j ∈ X) :
    UV.compress {i} {j} X = insert i (X.erase j) := by
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr hi) (singleton_subset_iff.mpr hj)]
  ext v
  have ne : i ≠ j := by rintro rfl; contradiction
  by_cases e : v = i
  · subst v; simp [ne]
  simp [e,and_comm]

private lemma outside (zi : z ≠ i) (zj : z ≠ j) :
    z ∈ UV.compress {i} {j} X ↔ z ∈ X := by
  unfold UV.compress
  split <;> simp [zi,zj]

private lemma stays (h : i ∈ X ∨ j ∉ X) :
    UV.compress {i} {j} X = X := by
  rw [UV.compress,ite_eq_right]
  exact fun v => h.elim (disjoint_singleton_left.mp v.1)
    (fun no => no (singleton_subset_iff.mp v.2))

private lemma commute (zi : z ≠ i) (zj : z ≠ j) (ai : a ≠ i) (aj : a ≠ j) :
    UV.compress {i} {j} (insert a (X.erase z)) =
       insert a ((UV.compress {i} {j} X).erase z) := by
  by_cases hi : i ∈ X
  · rw [stays (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨zi.symm,hi⟩))),stays (Or.inl hi)]
  by_cases hj : j ∈ X
  · rw [replacement (by simp [ai.symm,hi]) (mem_insert_of_mem (mem_erase.mpr ⟨zj.symm,hj⟩)),
      replacement hi hj,erase_insert_of_ne aj,erase_insert_of_ne zi.symm,
      erase_right_comm,insert_comm]
  rw [stays (Or.inr (by simp [aj.symm,hj])),stays (Or.inr hj)]

/-- The deletion commutes with compression at any two ordinary points. -/
theorem deletion_compress (F : Family n) (zi : z ≠ i) (zj : z ≠ j) :
    deletion (𝓒 {i} {j} F) z = 𝓒 {i} {j} (deletion F z) := by
  ext X
  simp only [deletion,mem_filter,UV.mem_compression,outside zi zj]
  constructor
  · rintro ⟨h,hz⟩
    rcases h with ⟨a,b⟩ | ⟨a,Y,b,e⟩
    · exact .inl ⟨⟨a,hz⟩,b,hz⟩
    · exact .inr ⟨fun h => a h.1,Y,⟨b,by rwa [← outside zi zj,e]⟩,e⟩
  rintro (⟨⟨a,hz⟩,b,_⟩ | ⟨a,Y,⟨b,hz⟩,e⟩)
  · exact ⟨.inl ⟨a,b⟩,hz⟩
  have off : z ∉ X := by rwa [← e,outside zi zj]
  exact ⟨.inr ⟨fun h => a ⟨h,off⟩,Y,b,e⟩,off⟩

/-- Proof by inspecting whether X moved and whether the replacement
point is among the two shifting labels. -/
theorem insertion_compress (zi : z ≠ i) (zj : z ≠ j) (p : Insertion F z) :
    Insertion (𝓒 {i} {j} F) z := by
  intro X hx hz a off
  rcases UV.mem_compression.mp hx with ⟨h,hc⟩ | ⟨out,Y,hy,rfl⟩
  · refine UV.mem_compression.mpr (.inl ⟨p X h hz a off,?_⟩)
    by_cases ai : a = i
    · subst a
      rw [stays (Or.inl (mem_insert_self _ _))]
      exact p X h hz i off
    by_cases aj : a = j
    · subst a
      by_cases ix : i ∈ X
      · rw [stays (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨zi.symm,ix⟩)))]
        exact p X h hz j off
      have jx : j ∉ X.erase z := fun g => off (mem_of_mem_erase g)
      rw [replacement (by simp [Ne.symm ai,ix]) (mem_insert_self _ _),erase_insert jx]
      exact p X h hz i ix
    rw [commute zi zj ai aj]
    exact p _ hc ((outside zi zj).mpr hz) _ (by rwa [outside ai aj])
  · have moved : i ∉ Y ∧ j ∈ Y := by
      by_contra! h
      rw [stays (show i ∈ Y ∨ j ∉ Y by tauto)] at out
      exact out hy
    obtain ⟨iy,jy⟩ := moved
    have zy := (outside zi zj).mp hz
    have ai : a ≠ i := by
      rintro rfl
      rw [replacement iy jy] at off
      exact off (mem_insert_self _ _)
    by_cases aj : a = j
    · subst a
      rw [replacement iy jy,erase_insert_of_ne zi.symm,erase_right_comm,insert_comm,
          insert_erase (mem_erase.mpr ⟨zj.symm,jy⟩)]
      have mem := p Y hy zy i iy
      exact UV.mem_compression.mpr (.inl ⟨mem,by rwa [stays (Or.inl (mem_insert_self _ _))]⟩)
    rw [← commute zi zj ai aj]
    exact UV.compress_mem_compression (p _ hy zy a (by rwa [outside ai aj] at off))

open Twin in
theorem deletion_count {q : ℕ} (W : Family (q+1)) :
    (part W false).card = (deletion W (Fin.last q)).card := by
  refine card_bij (fun X _ => liftEdge false X) ?_ ?_ ?_
  · intro X h
    exact mem_filter.mpr ⟨mem_part.mp h,by simp [liftEdge]⟩
  · intro X _ Y _ eq
    exact map_injective Fin.castSuccEmb eq
  · intro X hx
    obtain ⟨inW,off⟩ := mem_filter.mp hx
    let Y := (univ : Finset (Fin q)).filter fun i => i.castSucc ∈ X
    have e : liftEdge false Y = X := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [liftEdge,off]
      | cast i => rw [old]; simp [Y]
    exact ⟨Y,mem_part.mpr (by rwa [e]),e⟩

theorem shift (q k r : ℕ) : Statement q k r := by
  intro F u free ins
  let z := Fin.last q
  let P (W : Family (q+1)) := Insertion W z ∧ (deletion W z).card = (deletion F z).card
  have stable : ∀ W, P W → ∀ i j : Fin (q+1), i < j → ∀ X ∈ W, j ∈ X → i ∉ X →
      insert i (X.erase j) ∉ W → P (𝓒 {i} {j} W) := by
    intro W h i j lt X hx hj hi out
    have zi : z ≠ i := (lt.trans_le (Fin.le_last j)).ne.symm
    have zj : z ≠ j := fun eq => out (eq ▸ h.1 X hx (eq.symm ▸ hj) i hi)
    refine ⟨insertion_compress zi zj h.1,?_⟩
    rw [deletion_compress W zi zj,UV.card_compression,h.2]
  obtain ⟨G,sz,v,safe,sh,_,num⟩ := Twin.shift_free_with P stable F u free ⟨ins,rfl⟩
  have eq : (Twin.part G false).card = (Twin.part F false).card := by
    rw [deletion_count,deletion_count]
    exact num
  refine ⟨G,sh,v,safe,?_⟩
  rintro (_|_)
  · exact eq
  rw [Twin.split_card G,Twin.split_card F] at sz
  omega

#print axioms deletion_compress
#print axioms insertion_compress
#print axioms shift

end LastShift
end Erdos1020
