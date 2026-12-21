import Erdos1020General.PairStar

/-! On exactly twice the rank, the equality families choose one set in each complementary pair. -/
namespace Erdos1020.Rigidity.Two
open Finset Twin
variable {n r : ℕ} {F : Family n} {X : Finset (Fin n)}

def Transversal (r : ℕ) (F : Family n) :=
  ∀ X : Finset (Fin n), X.card = r → (X ∈ F ↔ Xᶜ ∉ F)

def mirror (F : Family n) := F.image (fun X => Xᶜ)

theorem reflected : X ∈ mirror F ↔ Xᶜ ∈ F := by
  constructor
  · intro h
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  exact fun h => mem_image.mpr ⟨Xᶜ,h,compl_compl X⟩

theorem flip_size (pop : 2*r = n) (h : X.card = r) : Xᶜ.card = r := by
  rw [card_compl,Fintype.card_fin,h]
  omega

theorem Transversal.intersects (t : Transversal r F)
    (pop : 2*r = n) (u : ∀ X ∈ F, X.card = r) : Inter F := by
  intro X hx Y hy d
  have eq : Y = Xᶜ := eq_of_subset_of_card_le (subset_compl_iff_disjoint_left.mpr d)
    (by rw [flip_size pop (u _ hx),u _ hy])
  exact (t _ (u _ hx)).mp hx (eq ▸ hy)

theorem mirror_card (h : Inter F) :
    (F ∪ mirror F).card = F.card + F.card := by
  have d : Disjoint F (mirror F) := by
    refine disjoint_left.mpr fun X hx hy => h _ hx _ (reflected.mp hy) ?_
    exact disjoint_compl_right
  rw [card_union_of_disjoint d,mirror,card_image_of_injective]
  intro X Y e
  simpa using congrArg (fun U : Finset (Fin n) => Uᶜ) e

theorem doubled (hr : 1 ≤ r) (pop : 2*r = n) :
    n.choose r = f n r 2 + f n r 2 := by
  rw [bound hr pop.le,size hr pop.le]
  have sym := Nat.choose_symm (show r ≤ n-1 by omega)
  rw [show n-1-r = r-1 by omega] at sym
  have pas : n.choose r = (n-1).choose (r-1) + (n-1).choose r := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact Nat.choose_succ_succ' n r
  rw [pas,← sym]

theorem exact_pairs (hr : 1 ≤ r) (pop : 2*r = n) (u : ∀ X ∈ F, X.card = r) :
    (¬ F.HasHypergraphMatching 2 ∧ F.card = f n r 2) ↔ Transversal r F := by
  have sub : F ∪ mirror F ⊆ layer n r := by
    intro X hx
    apply in_layer.mpr
    rcases mem_union.mp hx with x|x
    · exact u _ x
    simpa using flip_size pop (u _ (reflected.mp x))
  constructor
  · rintro ⟨free,eq⟩
    have d := inter hr u free
    have all := eq_of_subset_of_card_le sub (by rw [mirror_card d,eq,layer_size,doubled hr pop])
    intro X sz
    constructor
    · exact fun a b => d _ a _ b disjoint_compl_right
    intro b
    have inU : X ∈ F ∪ mirror F := all.symm ▸ in_layer.mpr sz
    exact (mem_union.mp inU).resolve_right (fun g => b (reflected.mp g))
  intro t
  have d := t.intersects pop u
  have all : F ∪ mirror F = layer n r := by
    apply Subset.antisymm sub
    intro X hx
    apply mem_union.mpr
    by_cases h : Xᶜ ∈ F
    · exact .inr (reflected.mpr h)
    exact .inl ((t X (in_layer.mp hx)).mpr h)
  refine ⟨d.safe,?_⟩
  have e := congrArg Finset.card all
  rw [mirror_card d,layer_size,doubled hr pop] at e
  omega

#print axioms Transversal.intersects
#print axioms mirror_card
#print axioms doubled
#print axioms exact_pairs
end Erdos1020.Rigidity.Two
