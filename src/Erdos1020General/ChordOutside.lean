import Erdos1020General.ChordSplit
import Erdos1020General.ChordShare
import Erdos1020General.ChordUpper

/-! The restriction away from a lower member can be estimated before
choosing the point that extends it. Counts are transported along the
order-preserving enumeration of its complement. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r q : ℕ} {G : Family n} {H : Row n → ℝ} {Y : Row n}

def LowerBound (k r : ℕ) (g h : ℝ) :=
  Score k r g h ≤ upWeight k r - (1:ℝ)/k * (upWeight k r - h)

def Away (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ∀ Y, 0 < H Y → LowerBound k r (K r univ (ind G) Y) (K (r-1) univ H Y)

theorem lower_arithmetic (hk : 2 ≤ k) (hr : 2 ≤ r) {d c g h : ℝ}
    (score : Score k r d c ≤ upWeight k r) (sub : h ≤ c)
    (split : g = (1-1/(k:ℝ))*d + 1/(k:ℝ)*c) : LowerBound k r g h := by
  have one : (1:ℝ)/k ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (show 1 ≤ k by omega)) (by positivity)
  have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (point_share hk hr :
    (1:ℝ)/k ≤ lowWeight k r)) (sub_nonpos.mpr sub)
  have f := mul_le_mul_of_nonneg_left score (sub_nonneg.mpr one)
  rw [LowerBound,split]
  unfold Score upWeight at f ⊢
  linarith only [e,f]

theorem diagonal_lower {G L : Family (q+1)} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (size : q = k*r-1) (ls : LSStatement k r)
    (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = r)
    (ul : ∀ Y ∈ L, Y.card = r-1) (free : ¬ G.HasHypergraphMatching k)
    (ins : Twin.Completes G L) {h : ℝ} (le : h ≤ density (r-1) L) :
    LowerBound k r (density r G) h := by
  have room : r ≤ q := (ChordCut.room hk hr size).trans (Nat.sub_le _ _)
  have link := link_bound (by omega : 1 ≤ r-1) (by omega : r-1 ≤ q) G L
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)]) ul ins
  have rank : r-1+1 = r := by omega
  have elig : Twin.part G true ⊆ Twin.eligible k r (Twin.part G false) := by
    have e := Twin.first_link (by omega : 1 ≤ k) sh (r := r-1) (by rwa [rank]) free
    rwa [rank] at e
  have del := Twin.delete_uniform ug
  have posk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have posr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have share : (r:ℝ)/(q+1) = 1/(k:ℝ) := by
    have e : (q:ℝ)+1 = (k:ℝ)*r := by
      exact_mod_cast (show q+1 = k*r by omega)
    rw [e]
    field_simp
  refine lower_arithmetic hk hr (d := density r (Twin.part G false)) ?_ (le.trans link) ?_
  · subst q
    apply comparison hk hr
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card elig)) _)
      (ls _ (Twin.part_shifted sh false) del)
  rw [density_split (by omega : 1 ≤ r) room,share]

theorem restrict_completes {L : Family n} (e : Fin q ↪o Fin n) (ins : Twin.Completes G L) :
    Twin.Completes (restrict e G) (restrict e L) := by
  intro X hx i off
  rw [mem_restrict,map_insert]
  exact ins _ (mem_restrict.mp hx) _ (by rwa [mem_map'])

theorem density_restrict {e : Fin q ↪o Fin n} (im : univ.map e.toEmbedding = Yᶜ)
    (ug : ∀ X ∈ G, X.card = r) :
    density r (restrict e G) = K r univ (ind G) Y := by
  have e' : Yᶜ.card = q := by rw [← im,card_map,card_univ,Fintype.card_fin]
  rw [K_count ug,e',density,restrict_card im]

theorem Pair.off_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) : Away k r G H := by
  classical
  intro Y hy
  obtain ⟨my,_,free⟩ := mem_filter.mp (p.support Y hy)
  have size := Twin.in_layer.mp my
  rw [Nat.add_sub_cancel] at free
  let q := k*r-1
  have sz : Yᶜ.card = q+1 := by
    rw [card_compl,Fintype.card_fin,size,pop,Nat.succ_mul]
    unfold q
    have : 1 ≤ k*r := by nlinarith
    omega
  let e := Yᶜ.orderEmbOfFin sz
  have im : univ.map e.toEmbedding = Yᶜ := map_orderEmbOfFin_univ _ _
  have sup : K (r-1) univ H Y ≤ K (r-1) univ (ind (Positives H)) Y :=
    avg_mono fun Z _ => p.dom Z
  have ins : Twin.Completes G (Positives H) := fun _ h _ a => p.insert (mem_filter.mp h).2 a
  rw [← density_restrict im p.uniform]
  apply diagonal_lower hk hr rfl ls (restrict_shifted e p.shifted) (restrict_uniform e p.uniform)
    (restrict_uniform e p.pos_uniform) (restrict_free im free) (restrict_completes e ins)
  rwa [density_restrict im p.pos_uniform]

#print axioms lower_arithmetic
#print axioms diagonal_lower
#print axioms Pair.off_lower
end Erdos1020.Slice
