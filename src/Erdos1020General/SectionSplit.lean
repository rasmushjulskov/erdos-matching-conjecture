import Erdos1020General.SectionOrder

/-! Split two disjoint rows at a distinguished label. The correction for
the through section appears twice when both ranks agree. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n r t u : ℕ} {S X : Row n} {a : Fin n}

def part (a : Fin n) (f : Row n → ℝ) (Z : Row n) := f (insert a Z)

theorem K_in (ha : a ∉ S) (f : Row n → ℝ) (t : ℕ) (X : Row n) :
    K t (insert a S) f (insert a X) = K t S f X := by
  have e : insert a S \ insert a X = S \ X := by
    ext x
    by_cases h : x = a
    · simp [h,ha]
    simp [h]
  rw [K,e,K]

theorem K_out (ha : a ∉ S) (f : Row n → ℝ) (ht : 1 ≤ t) (hx : X ∈ layer r S) :
    let q := (t:ℝ) / (S.card+1-(r:ℝ))
    K t (insert a S) f X = q * K (t-1) S (part a f) X + (1-q) * K t S f X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have off : a ∉ X := fun h => ha (sub h)
  have e : insert a S \ X = insert a (S \ X) := by
    ext x
    by_cases h : x = a
    · simp [h,off]
    simp [h]
  have no : a ∉ S \ X := fun h => ha (mem_sdiff.mp h).1
  dsimp only [K,part]
  rw [e,avg_insert _ a no t ht,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sz,
    show (S.card:ℝ) - r + 1 = S.card+1-(r:ℝ) by ring]
  rfl

theorem section_dot (ha : a ∉ S) (f g : Row n → ℝ) (hr : 1 ≤ r)
    (ht : 1 ≤ t) (room : r ≤ S.card) :
    let p := (r:ℝ) / (S.card+1)
    let q := (t:ℝ) / (S.card+1)
    dot (layer r (insert a S)) f (K t (insert a S) g) =
      p * dot (layer (r-1) S) (part a f) (K t S g) +
      q * dot (layer r S) f (K (t-1) S (part a g)) +
      (1-p-q) * dot (layer r S) f (K t S g) := by
  let c := (t:ℝ) / (S.card+1-(r:ℝ))
  have ineq : (S.card:ℝ) + 1 - r > 0 := by
    have rr : (r:ℝ) ≤ S.card := by exact_mod_cast room
    linarith only [rr]
  have e : (1 - (r:ℝ)/(S.card+1)) * c = (t:ℝ)/(S.card+1) := by
    unfold c
    field_simp
  have l : dot (layer r S) f (K t (insert a S) g) =
      c * dot (layer r S) f (K (t-1) S (part a g)) +
        (1-c) * dot (layer r S) f (K t S g) := by
    unfold dot
    rw [← avg_mul_left,← avg_mul_left,← avg_add]
    refine avg_congr fun X hx => ?_
    rw [K_out ha _ ht hx]
    dsimp only [c]
    ring
  dsimp only
  unfold dot at l ⊢
  rw [avg_insert S a ha r hr,l]
  simp_rw [K_in ha]
  unfold part at *
  rw [← e]
  ring

theorem joint_section (ha : a ∉ S) (f : Row n → ℝ) (ht : 1 ≤ t)
    (hu : t ≤ r) (room : r+r ≤ (insert a S).card) :
    let p := (t:ℝ) / (S.card+1)
    dot (layer r (insert a S)) (nested t f) (K r (insert a S) (nested t f)) =
      (1-2*p) * dot (layer t S) f (K t S f) +
      2*p * dot (layer (t-1) S) (part a f) (K t S f) := by
  dsimp only
  rw [shorten_both room hu,section_dot ha f f ht ht
    (by rw [card_insert_of_notMem ha] at room; omega)]
  rw [comm _ f (K (t-1) S _),dotK,comm _ _ (part a f)]
  ring

#print axioms section_dot
#print axioms joint_section
end Erdos1020.Slice.Ordered.Sections
