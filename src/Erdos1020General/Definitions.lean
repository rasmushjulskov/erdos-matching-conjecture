/-
Copyright 2026 The Formal Conjectures Authors (definitions excerpted at 9097e2f90e66).
Licensed under the Apache License, Version 2.0.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin

/-!
# Erdős Problem #1020 (Erdős Matching Conjecture) — General `k` Starter Definitions

Token-identical definitions from `google-deepmind/formal-conjectures` commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/ErdosProblems/1020.lean`),
plus the general-`k` conjectured value and a sorry-free `K4Base` interface for
reusing our proved `k = 4` theorems as a base case in `k ≥ 5` / general-`k` work.
-/

namespace Finset
variable {V : Type*} [DecidableEq V]

def HasHypergraphMatching (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset V)).Pairwise Disjoint

end Finset

namespace Hypergraph

open scoped Classical in
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

end Hypergraph

namespace Erdos1020

noncomputable def f (n r k : ℕ) : ℕ :=
  Hypergraph.extremalNumber n r fun H ↦ ¬ H.HasHypergraphMatching k

/-- Conjectured extremal value in the Erdős Matching Conjecture for `n ≥ r * k - 1`. -/
def emcBound (n r k : ℕ) : ℕ :=
  max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

/-- Exact statement of Erdős Problem #1020 at matching size `k` and rank `r`. -/
def EMCStatement (r k : ℕ) : Prop :=
  ∀ n : ℕ, r * k - 1 ≤ n → f n r k = emcBound n r k

/--
Clean, `sorry`-free interface for our proved `k = 4` results (see `MAP.md`).
Develop `k ≥ 5` and general-`k` reductions parameterized by `K4Base` without
recompiling the 3,763-module `k = 4` proof; instantiate from the finalized
`FourMatching` package when assembling an unconditional theorem.
-/
structure K4Base : Prop where
  erdos_1020_4 : ∀ r n : ℕ, 1 ≤ r → r * 4 - 1 ≤ n → f n r 4 = emcBound n r 4
  four_all_ranks : ∀ r n : ℕ, 1 ≤ r →
    f n r 4 =
      if n < 4 * r then n.choose r
      else if n = 4 * r then (n - 1).choose r
      else n.choose r - (n - 3).choose r
  four_equality : ∀ r n : ℕ, 1 ≤ r → ∀ F : Finset (Finset (Fin n)),
    ((∀ a ∈ F, a.card = r) ∧ ¬ F.HasHypergraphMatching 4 ∧
      F.card =
        if n < 4 * r then n.choose r
        else if n = 4 * r then (n - 1).choose r
        else n.choose r - (n - 3).choose r) ↔
    (if n < 4 * r then ∀ a, a ∈ F ↔ a.card = r
     else
       (4 * r + 1 ≤ n ∧ ∃ T : Finset (Fin n), T.card = 3 ∧
         ∀ a, a ∈ F ↔ a.card = r ∧ ¬ Disjoint a T) ∨
       ((n = 4 * r ∨ r = 2 ∧ n = 9) ∧ ∃ S : Finset (Fin n), S.card = 4 * r - 1 ∧
         ∀ a, a ∈ F ↔ a ⊆ S ∧ a.card = r))

end Erdos1020
