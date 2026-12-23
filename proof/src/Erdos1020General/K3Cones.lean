import Erdos1020General.K3Shift

/-!
# Counting excluded pairs and triples on eight points

Each absent sorted tuple rules out every coordinatewise larger tuple.
Only the sizes of these small unions of sets need evaluation. The input
list need not exhaust the layer, since a lower bound on omissions suffices.
-/

namespace Erdos1020.Triples
open Finset Twin

abbrev V := Fin 8
abbrev Pair := V × V
abbrev Triple := V × V × V

def edge (x : Pair) : Finset V := {x.1, x.2}
def row (x : Triple) : Finset V := {x.1, x.2.1, x.2.2}
def pairs : List Pair :=
  (List.finRange 8).flatMap fun i => ((List.finRange 8).filter (i < ·)).map fun j => (i,j)
def triples : List Triple :=
  pairs.flatMap fun p => ((List.finRange 8).filter (p.2 < ·)).map fun l => (p.1,p.2,l)

variable {A : Family 8}

private lemma lower (sh : IsLeftShifted A) {i j : V} {X : Finset V}
    (m : insert j X ∈ A) (le : i ≤ j) (hi : i ∉ X) (hj : j ∉ X) : insert i X ∈ A := by
  rcases le.eq_or_lt with rfl | lt
  · exact m
  have t := sh i j lt _ m (mem_insert_self _ _) (by simp [lt.ne, hi])
  rwa [erase_insert hj] at t

lemma lower_pair (sh : IsLeftShifted A) {a b : Pair} (ha : a.1 < a.2) (hb : b.1 < b.2)
    (le : a ≤ b) (m : edge b ∈ A) : edge a ∈ A := by
  have m' : ({a.1, b.2} : Finset V) ∈ A :=
    lower sh m le.1 (by simp [(le.1.trans_lt hb).ne]) (by simp [hb.ne])
  rw [pair_comm] at m'
  rw [edge, pair_comm]
  exact lower sh m' le.2 (by simp [ha.ne']) (by simp [(le.1.trans_lt hb).ne'])

lemma lower_triple (sh : IsLeftShifted A) {a b : Triple}
    (ha : a.1 < a.2.1 ∧ a.2.1 < a.2.2) (hb : b.1 < b.2.1 ∧ b.2.1 < b.2.2)
    (le : a ≤ b) (m : row b ∈ A) : row a ∈ A := by
  have h := le.1.trans_lt hb.1
  have t := le.2.1.trans_lt hb.2
  have v := h.trans hb.2
  have m₁ : ({a.1, b.2.1, b.2.2} : Finset V) ∈ A :=
    lower sh m le.1 (by simp [h.ne, v.ne]) (by simp [hb.1.ne, (hb.1.trans hb.2).ne])
  rw [insert_comm] at m₁
  have m₂ : ({a.2.1, a.1, b.2.2} : Finset V) ∈ A :=
    lower sh m₁ le.2.1 (by simp [ha.1.ne', t.ne]) (by simp [h.ne', hb.2.ne])
  rw [insert_comm, pair_comm, insert_comm] at m₂
  rw [row, pair_comm, insert_comm]
  exact lower sh m₂ le.2.2 (by simp [ha.2.ne', (ha.1.trans ha.2).ne']) (by simp [t.ne', v.ne'])

def excluded {α : Type} [LE α] [DecidableLE α] (f : α → Finset V) (xs bad : List α) :=
  ((xs.filter fun x => bad.any fun a => decide (a ≤ x)).map f).toFinset

private theorem cap {α : Type} [LE α] [DecidableLE α] {r n : ℕ}
    (f : α → Finset V) (xs bad : List α) (u : ∀ X ∈ A, X.card = r)
    (size : ∀ x ∈ xs, (f x).card = r)
    (ban : ∀ a ∈ bad, f a ∉ A)
    (down : ∀ a ∈ bad, ∀ x ∈ xs, a ≤ x → f x ∈ A → f a ∈ A)
    (count : n + (excluded f xs bad).card = Nat.choose 8 r) : A.card ≤ n := by
  have sub : excluded f xs bad ⊆ layer 8 r \ A := by
    intro X hX
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hX)
    obtain ⟨m, b⟩ := List.mem_filter.mp hx
    obtain ⟨a, ha, e⟩ := List.any_eq_true.mp b
    exact mem_sdiff.mpr ⟨in_layer.mpr (size x m),
      fun p => ban a ha (down a ha x m (of_decide_eq_true e) p)⟩
  have eq := card_sdiff_add_card_eq_card (show A ⊆ layer 8 r from
    fun _ m => in_layer.mpr (u _ m))
  rw [layer_size] at eq
  have := card_le_card sub
  omega

set_option maxHeartbeats 1000000

theorem cap_pairs (sh : IsLeftShifted A) (u : ∀ X ∈ A, X.card = 2)
    (n : ℕ) (bad : List Pair) (ban : ∀ a ∈ bad, edge a ∉ A)
    (order : ∀ a ∈ bad, a.1 < a.2)
    (count : n + (excluded edge pairs bad).card = 28) : A.card ≤ n := by
  have sorted : ∀ x ∈ pairs, x.1 < x.2 := by decide +kernel
  exact cap edge pairs bad u (by decide +kernel) ban
    (fun a ha x hx => lower_pair sh (order a ha) (sorted x hx)) count

theorem cap_triples (sh : IsLeftShifted A) (u : ∀ X ∈ A, X.card = 3)
    (n : ℕ) (bad : List Triple) (ban : ∀ a ∈ bad, row a ∉ A)
    (order : ∀ a ∈ bad, a.1 < a.2.1 ∧ a.2.1 < a.2.2)
    (count : n + (excluded row triples bad).card = 56) : A.card ≤ n := by
  have sorted : ∀ x ∈ triples, x.1 < x.2.1 ∧ x.2.1 < x.2.2 := by decide +kernel
  exact cap row triples bad u (by decide +kernel) ban
    (fun a ha x hx => lower_triple sh (order a ha) (sorted x hx)) count

end Erdos1020.Triples

#print axioms Erdos1020.Triples.cap_pairs
#print axioms Erdos1020.Triples.cap_triples
