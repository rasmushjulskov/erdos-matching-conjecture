import Erdos1020General.ReverseClique

/-! A full deletion at the clique endpoint has empty link. At the star
endpoint insertion forces the whole family to meet the same centres. -/

namespace Erdos1020.Rigidity
open Finset Twin
variable {n q k r d c p : ℕ} {F : Family (n+1)}

lemma equal_layers (kn : k-1 ≤ n)
    (a : (c+p) * (part F false).card ≤ c * q.choose (d+2) + p * star n (k-1) (d+2))
    (b : (c+p) * (part F true).card ≤ p * star n (k-1) (d+1))
    (eq : (c+p)*F.card = c*q.choose (d+2) + p*star (n+1) (k-1) (d+2)) :
    (c+p)*(part F false).card = c*q.choose (d+2) + p*star n (k-1) (d+2) ∧
    (c+p)*(part F true).card = p*star n (k-1) (d+1) := by
  rw [split_card F,Nat.mul_add,pascal kn,Nat.mul_add p,← Nat.add_assoc,show d+1+1 = d+2 by rfl] at eq
  omega

lemma to_sections (X : Finset (Fin (n+1))) : ∃ t Y, liftEdge t Y = X := by
  let Y := (univ : Finset (Fin n)).filter fun i => i.castSucc ∈ X
  refine ⟨decide (Fin.last n ∈ X),Y,?_⟩
  ext i
  induction i using Fin.lastCases with
  | last => by_cases h : Fin.last n ∈ X <;> simp [liftEdge,h]
  | cast i => rw [old]; simp [Y]

theorem extend_clique (u : ∀ X ∈ F, X.card = r)
    (del : Clique q r (part F false)) (empty : (part F true).card = 0) : Clique q r F := by
  have num : F.card = q.choose r := by rw [split_card,empty,del.card,add_zero]
  obtain ⟨S,sz,all⟩ := del
  let B := S.map Fin.castSuccEmb
  have cb : B.card = q := by unfold B; rw [card_map,sz]
  have sub : F ⊆ B.powersetCard r := by
    intro X hx
    refine mem_powersetCard.mpr ⟨?_,u _ hx⟩
    obtain ⟨(_|_),Y,rfl⟩ := to_sections X
    · exact map_subset_map.mpr ((all _).mp (mem_part.mpr hx)).1
    have m := mem_part.mpr hx
    rw [card_eq_zero.mp empty] at m
    exact (notMem_empty Y m).elim
  have e := eq_of_subset_of_card_le sub (by rw [card_powersetCard,cb,num])
  exact ⟨B,cb,fun X => by rw [e,mem_powersetCard]⟩

theorem deletion_cover (room : r+1 ≤ n-(k-1)) (sh : IsLeftShifted F)
    (u : ∀ X ∈ F, X.card = r+1) (del : IsStar k (r+1) (part F false)) :
    Covered k F := by
  obtain ⟨C,c,all⟩ := del
  refine ⟨C.map Fin.castSuccEmb,by rw [card_map,c],?_⟩
  intro X hx off
  obtain ⟨t,Y,rfl⟩ := to_sections X
  have dis : Disjoint Y C := by
    apply disjoint_left.mpr
    intro i hi ic
    exact disjoint_left.mp off (old.mpr hi) (mem_map.mpr ⟨i,ic,rfl⟩)
  cases t with
  | false => exact ((all _).mp (mem_part.mpr hx)).2 dis
  | true =>
    have hy := mem_part.mpr hx
    have lt : (Y ∪ C).card < (univ : Finset (Fin n)).card := by
      rw [card_union_of_disjoint dis,c,link_uniform u _ hy,card_univ,Fintype.card_fin]
      omega
    obtain ⟨z,_,no⟩ := exists_mem_notMem_of_card_lt_card lt
    rw [mem_union,not_or] at no
    exact ((all _).mp (completes sh _ hy z no.1)).2 (disjoint_insert_left.mpr ⟨no.2,dis⟩)

theorem at_clique (pos : 0 < c+p) (u : ∀ X ∈ F, X.card = r+1)
    (zero : p = 0) (del : Clique q (r+1) (part F false))
    (link : (c+p)*(part F true).card = p*star n (k-1) r) :
    p = 0 ∧ Clique q (r+1) F := by
  refine ⟨zero,extend_clique u del ?_⟩
  rw [show p*star n (k-1) r = 0 by rw [zero,zero_mul]] at link
  exact (Nat.mul_eq_zero.mp link).resolve_left pos.ne'

theorem at_star (room : r+1 ≤ n-(k-1)) (pos : 0 < c+p) (sh : IsLeftShifted F)
    (u : ∀ X ∈ F, X.card = r+1) (zero : c = 0) (del : IsStar k (r+1) (part F false))
    (eq : (c+p)*F.card = c*q.choose (r+1) + p*star (n+1) (k-1) (r+1)) :
    c = 0 ∧ IsStar k (r+1) F := by
  refine ⟨zero,(deletion_cover room sh u del).full u ?_⟩
  subst c
  simp only [zero_add,zero_mul] at eq pos
  exact Nat.le_of_mul_le_mul_left eq.ge pos

#print axioms equal_layers
#print axioms extend_clique
#print axioms deletion_cover
#print axioms at_star
end Erdos1020.Rigidity
