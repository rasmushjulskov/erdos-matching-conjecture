import Erdos1020General.EqualityTransfer
import Erdos1020General.LS3HallDual

/-! The two sections of a shifted intersecting family. -/
namespace Erdos1020.Rigidity.Two
open Finset Twin
variable {n r : ℕ} {F : Family n} {G : Family (n+1)}

def Inter (F : Family n) :=
  ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B

theorem inter (hr : 1 ≤ r) (u : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 2) : Inter F := by
  intro X hx Y hy d
  have ne : X ≠ Y := by
    rintro rfl
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card from hr.trans_eq (u _ hx).symm)
    exact disjoint_left.mp d hi hi
  apply free
  refine ⟨{X,Y}, ?_, card_eq_two.mpr ⟨_,_,ne,rfl⟩, ?_⟩
  · rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,hy⟩
  intro A hA B hB ab
  simp only [mem_coe,mem_insert,mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    first | exact (ab rfl).elim | exact d | exact d.symm

theorem Inter.safe (h : Inter F) : ¬ F.HasHypergraphMatching 2 := by
  rintro ⟨M,sub,sz,pair⟩
  obtain ⟨X,Y,ne,rfl⟩ := card_eq_two.mp sz
  have x : X ∈ ({X,Y} : Family n) := mem_insert_self _ _
  have y : Y ∈ ({X,Y} : Family n) := mem_insert_of_mem (mem_singleton_self _)
  exact h X (sub x) Y (sub y) (pair x y ne)

theorem cross (sh : IsLeftShifted G) (u : ∀ X ∈ G, X.card = r+1)
    (free : ¬ G.HasHypergraphMatching 2) :
    ∀ X ∈ part G false, ∀ Y ∈ part G true, ¬ Disjoint X Y := by
  classical
  intro X hx Y hy d
  apply (mem_filter.mp (first_link (by decide : 1 ≤ 2) sh u free hy)).2.2
  refine ⟨{X},singleton_subset_iff.mpr (mem_filter.mpr ⟨hx,d⟩),by simp,?_⟩
  simp

theorem link_inter (room : 2*r < n) (sh : IsLeftShifted G)
    (u : ∀ X ∈ G, X.card = r+1) (free : ¬ G.HasHypergraphMatching 2) :
    Inter (part G true) := by
  intro X hx Y hy d
  have lt : (X ∪ Y).card < (univ : Finset (Fin n)).card := by
    rw [card_union_of_disjoint d,link_uniform u _ hx,link_uniform u _ hy,card_univ,
      Fintype.card_fin]; omega
  obtain ⟨i,_,no⟩ := exists_mem_notMem_of_card_lt_card lt
  rw [mem_union,not_or] at no
  exact cross sh u free _ (completes sh _ hx i no.1) _ hy
    (disjoint_insert_left.mpr ⟨no.2,d⟩)

theorem size (hr : 1 ≤ r) (pop : 2*r ≤ n) :
    starSize 2 n r = (n-1).choose (r-1) := by
  unfold starSize Twin.star
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp [Nat.choose_succ_succ']

theorem bound (hr : 1 ≤ r) (pop : 2*r ≤ n) : f n r 2 = starSize 2 n r := by
  rw [twinEndBridge (by omega) hr (LS3Hall.ls_two _ hr) n (by omega),emcBound]
  rw [show n-2+1 = n-(2-1) by omega]
  apply max_eq_right
  change (r*2-1).choose r ≤ starSize 2 n r
  have s := Nat.choose_symm (show r ≤ r*2-1 by omega)
  rw [show r*2-1-r = r-1 by omega] at s
  rw [← s,size hr pop]
  exact Nat.choose_le_choose _ (by omega)

theorem link_large (hr : 1 ≤ r) (pop : 2*(r+1) ≤ n)
    (u : ∀ X ∈ G, X.card = r+1) (free : ¬ G.HasHypergraphMatching 2)
    (big : starSize 2 (n+1) (r+1) ≤ G.card) :
    starSize 2 n r ≤ (part G true).card := by
  have small := LS3Hall.ekr_fin (by omega : 1 ≤ r+1) pop (delete_uniform u)
    (inter (by omega) (delete_uniform u) (delete_free free))
  rw [size (by omega) (by omega),split_card] at big
  rw [size hr (by omega)]
  have eq : n.choose r = (n-1).choose (r-1) + (n-1).choose r := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact Nat.choose_succ_succ' n r
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,eq] at big
  rw [Nat.add_sub_cancel] at small
  omega

#print axioms inter
#print axioms Inter.safe
#print axioms cross
#print axioms link_inter
#print axioms size
#print axioms bound
#print axioms link_large
end Erdos1020.Rigidity.Two
