import Erdos1020General.TwinShift

/-! The two last-vertex sections in TwinEndTower. Working on actual sections
avoids constructing the maximal filling or counting its deeper layers. -/

namespace Erdos1020
open Finset
namespace Twin
variable {n k r : ℕ}

def layer (n r : ℕ) : Family n := univ.powersetCard r

@[simp] theorem in_layer {a : Finset (Fin n)} : a ∈ layer n r ↔ a.card = r := by
  simp [layer]

@[simp] theorem layer_size : (layer n r).card = n.choose r := by simp [layer]

def Completes (G H : Family n) : Prop :=
  ∀ a ∈ H, ∀ x : Fin n, x ∉ a → insert x a ∈ G

/-- B₁(G) with both the insertion test and the matching test. -/
noncomputable def eligible (k r : ℕ) (G : Family n) : Family n := by
  classical
  exact (layer n (r - 1)).filter fun a =>
    (∀ x : Fin n, x ∉ a → insert x a ∈ G) ∧
    ¬ (G.filter fun b => Disjoint b a).HasHypergraphMatching (k - 1)

def star (n s r : ℕ) := n.choose r - (n - s).choose r

end Twin
open Twin

/-- The LS chord inequality, with q = kr−1 and s = k−1. Clearing the
density denominators gives |G| S(q,s,r−1) + |B₁| C(q−s,r) ≤ C(q,r) S(q,s,r−1).
At rank one both coefficients vanish and the bridge needs no hypothesis. -/
def LSStatement (k r : ℕ) : Prop :=
  let q := k * r - 1
  let s := k - 1
  ∀ G : Family q, IsLeftShifted G → (∀ a ∈ G, a.card = r) →
    G.card * star q s (r - 1) + (eligible k r G).card * (q - s).choose r ≤
      q.choose r * star q s (r - 1)

/-- Equivalently, test every admissible pair. Only G must be shifted.
No maximality or shifting assumption is needed on H. -/
theorem ls_iff_pairs (k r : ℕ) :
    LSStatement k r ↔
      let q := k * r - 1
      let s := k - 1
      ∀ G H : Family q, IsLeftShifted G → (∀ a ∈ G, a.card = r) →
        (∀ a ∈ H, a.card = r - 1) → Completes G H →
        (∀ a ∈ H, ¬ (G.filter fun b => Disjoint b a).HasHypergraphMatching s) →
        G.card * star q s (r - 1) + H.card * (q - s).choose r ≤
          q.choose r * star q s (r - 1) := by
  classical
  constructor
  · intro ls q s G H sh ug uh ins free
    have sub : H ⊆ eligible k r G := fun a ha =>
      mem_filter.mpr ⟨in_layer.mpr (uh a ha), ins _ ha, free _ ha⟩
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) _)
      (ls G sh ug)
  · intro test G sh ug
    apply test G (eligible k r G) sh ug
    · exact fun _ ha => in_layer.mp (mem_filter.mp ha).1
    · exact fun _ ha => (mem_filter.mp ha).2.1
    · exact fun _ ha => (mem_filter.mp ha).2.2

namespace Twin
variable {n k r : ℕ} {F : Family (n+1)} {a b : Finset (Fin n)} {t : Bool}

def liftEdge (t : Bool) (a : Finset (Fin n)) : Finset (Fin (n+1)) :=
  if t then insert (Fin.last n) (a.map Fin.castSuccEmb) else a.map Fin.castSuccEmb

@[simp] lemma old {x : Fin n} : x.castSucc ∈ liftEdge t a ↔ x ∈ a := by
  cases t <;> simp [liftEdge]

private lemma inj (t : Bool) : Function.Injective (liftEdge (n := n) t) := by
  intro a b eq
  ext x
  rw [← old (t := t), eq, old]

private lemma diff (a b : Finset (Fin n)) : liftEdge false a ≠ liftEdge true b := by
  intro h
  have m : Fin.last n ∈ liftEdge false a := h.symm ▸
    (by simp [liftEdge] : Fin.last n ∈ liftEdge true b)
  simp [liftEdge] at m

def part (F : Family (n+1)) (t : Bool) : Family n :=
  univ.filter fun a => liftEdge t a ∈ F

@[simp] lemma mem_part : a ∈ part F t ↔ liftEdge t a ∈ F := by simp [part]

theorem split_card (F : Family (n+1)) :
    F.card = (part F false).card + (part F true).card := by
  let L := (part F false).image (liftEdge false)
  let R := (part F true).image (liftEdge true)
  have dis : Disjoint L R := by
    refine disjoint_left.mpr fun x l r => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp l
    obtain ⟨b, _, e⟩ := mem_image.mp r
    exact diff _ _ e.symm
  have eq : F = L ∪ R := by
    apply Subset.antisymm
    · intro X m
      let a := (univ : Finset (Fin n)).filter fun i => i.castSucc ∈ X
      have ex : ∃ t, X = liftEdge t a := by
        refine ⟨decide (Fin.last n ∈ X), ?_⟩
        ext i
        induction i using Fin.lastCases with
        | last => by_cases h : Fin.last n ∈ X <;> simp [liftEdge, h]
        | cast i => rw [old]; simp [a]
      obtain ⟨t, h⟩ := ex
      have v := mem_image_of_mem (liftEdge t) (mem_part.mpr (h ▸ m : liftEdge t a ∈ F))
      cases t
      · exact mem_union_left _ (h.symm ▸ v : X ∈ L)
      · exact mem_union_right _ (h.symm ▸ v : X ∈ R)
    · apply union_subset <;> intro x hx <;>
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx <;> exact mem_part.mp ha
  exact (congrArg card eq).trans ((card_union_of_disjoint dis).trans
    (congrArg₂ (· + ·) (card_image_of_injective _ (inj false)) (card_image_of_injective _ (inj true))))

lemma delete_uniform (u : ∀ a ∈ F, a.card = r) : ∀ a ∈ part F false, a.card = r := by
  intro a h
  simpa [liftEdge] using u _ (mem_part.mp h)

lemma link_uniform (u : ∀ a ∈ F, a.card = r + 1) : ∀ a ∈ part F true, a.card = r := by
  intro a h
  simpa [liftEdge] using u _ (mem_part.mp h)

lemma part_shifted (sh : IsLeftShifted F) (t : Bool) : IsLeftShifted (part F t) := by
  intro i j ij e he hj hi
  have h := sh _ _ (Fin.castSucc_lt_castSucc_iff.mpr ij) _ (mem_part.mp he)
    (old.mpr hj) (fun v => hi (old.mp v))
  rw [mem_part]
  convert h using 1
  ext z
  induction z using Fin.lastCases with
  | last => cases t <;> simp [liftEdge, (Fin.castSucc_lt_last j).ne.symm]
  | cast z => simp

lemma completes (sh : IsLeftShifted F) : Completes (part F false) (part F true) := by
  intro a ha x hx
  have h := sh _ _ (Fin.castSucc_lt_last x) _ (mem_part.mp ha)
    (by simp [liftEdge]) (fun h => hx (old.mp h))
  apply mem_part.mpr
  simpa [liftEdge] using h

/-- Deleting the penultimate vertex in the last link gives a subset of
the previous link by shifting the last vertex to the penultimate one. -/
theorem next_link {W : Family (n+1+1)} (sh : IsLeftShifted W) :
    part (part W true) false ⊆ part (part W false) true := by
  intro a ha
  apply mem_part.mpr
  exact completes sh _ (mem_part.mp ha) (Fin.last n) (by simp [liftEdge])

private lemma low_disjoint : Disjoint b a → Disjoint (liftEdge false b) (liftEdge t a) := by
  intro d
  apply disjoint_left.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simp [liftEdge]
  | cast i => rw [old, old]; exact fun x y => disjoint_left.mp d x y

lemma delete_free (free : ¬ F.HasHypergraphMatching k) :
    ¬ (part F false).HasHypergraphMatching k := by
  rintro ⟨P, sub, sz, pair⟩
  apply free
  refine ⟨P.image (liftEdge false), ?_, by rw [card_image_of_injective _ (inj _), sz], ?_⟩
  · intro b hb
    obtain ⟨a, m, rfl⟩ := mem_image.mp hb
    exact mem_part.mp (sub m)
  intro x hx y hy ne
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  exact low_disjoint (pair hb ha fun h => ne (congrArg _ h))

theorem first_link (hk : 1 ≤ k) (sh : IsLeftShifted F) (u : ∀ a ∈ F, a.card = r + 1)
    (free : ¬ F.HasHypergraphMatching k) :
    part F true ⊆ eligible k (r+1) (part F false) := by
  classical
  intro a ha
  refine mem_filter.mpr ⟨in_layer.mpr (link_uniform u a ha), completes sh _ ha, ?_⟩
  rintro ⟨P, sub, sz, pair⟩
  apply free
  refine ⟨insert (liftEdge true a) (P.image (liftEdge false)), ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | m
    · exact mem_part.mp ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp m
    exact mem_part.mp (mem_filter.mp (sub hb)).1
  · rw [card_insert_of_notMem, card_image_of_injective _ (inj _), sz, Nat.sub_add_cancel hk]
    intro hx
    obtain ⟨b, _, e⟩ := mem_image.mp hx
    exact diff _ _ e
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
  · exact (ne rfl).elim
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact (low_disjoint (mem_filter.mp (sub hb)).2).symm
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact low_disjoint (mem_filter.mp (sub hb)).2
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
  exact low_disjoint (pair hb hc fun h => ne (congrArg _ h))

end Twin
end Erdos1020
#print axioms Erdos1020.ls_iff_pairs
