import Erdos1020General.SignWitnessDyadSound

/-! Numerical sign and factor conditions for the actual Dyad verifier.
The remaining link to a moment program is a symbolic permutation. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad Erdos1020.Symbolic Erdos1020.Domains
open Traces.Moments

variable {p : Spot} {m r : ℕ} {a : Wire.Area} {z : Region} {l : Layout}
    {T : Erdos1020.Dyad.Table} {b : ByteArray}

structure Matches (a : Wire.Area) (z : Region) (T : Erdos1020.Dyad.Table) : Prop where
  schedule : Compiles (reversed Gate.bank) T.layout.palette T.compiled
  blocks : T.ds = panels a z
  den : T.den = denominator a z
  caps : T.caps = costs a z
  columns : T.layout.cols.size = width z

theorem finite_weights {g : Grid} (site : Site g) (d : ℕ) {ds : List ℕ}
    (h : ds = shapes (m+1) z) (u : Hints) :
    ∃ w : Fin (height (m+1) z) → ℝ, Certificate.readAt w = Hints.atSite site d ds u := by
  have size (ds : List ℕ) (xs : List (Array Digits)) :
      (Hints.realBlocks site d ds xs).length = Certificate.extent ds := by
    induction ds generalizing xs with
    | nil => rfl
    | cons n ds ih =>
      rw [Hints.realBlocks,List.length_append,Hints.block_length,ih,Certificate.extent]
  have len : (Hints.realWeights site d ds u).length = height (m+1) z := by
    rw [Hints.realWeights,List.length_append,size,Hints.freeValues,List.length_map,
      List.length_range,h,rows]
  refine ⟨fun i => Hints.atSite site d ds u i.val,?_⟩
  funext i
  unfold Certificate.readAt Hints.atSite
  split
  · rfl
  rw [List.getElem?_eq_none (by omega)]
  rfl

/-- Only the variance floor and the cap bounds on real coordinates enter
the strict sign. This assertion has no hypothesis about an admissible book. -/
def Separates (m r : ℕ) (z : Region) (l : Layout) : Prop :=
  ∃ w : Fin (height (m+1) z) → ℝ, Certificate.Factored (Certificate.readAt w) 6 (shapes (m+1) z) ∧
  ∀ y : ℕ → ℝ, y 0 = 1 → 1/(denominator (Wire.area m r) z : ℝ) ≤ y 4 →
  (∀ j < width z, |y j| ≤ (Score.get (costs (Wire.area m r) z) j : ℝ)) →
  weighted y (gathered (Erdos1020.Symbolic.target (Parameters.exactInputs m r))
    (reversed Gate.bank) l (Certificate.readAt w)) < 0

theorem Matches.sign (c : Matches p.area z T) (pt : Encoded p m r)
    (ok : (T.read p b).passes = true) : Separates m r z T.layout := by
  obtain ⟨eq,t,h⟩ := pt
  rw [eq] at c
  have ds := c.blocks.trans (panels_eq m r z)
  unfold Table.read at ok
  split at ok
  · simp only [Table.score,Spot.score] at ok
    split at ok
    · rename_i room
      have valid : p.grid.step = 1 ∨ p.factors+p.factors+p.grid.order < p.grid.step :=
        of_decide_eq_true room
      let hints := Binary.hints p T.ds b
      have rel := c.schedule.captures (l := T.layout) valid h T.ds hints
      obtain ⟨w,weight⟩ := finite_weights t p.factors ds hints
      refine ⟨w,?_⟩
      rw [weight]
      constructor
      · rw [← ds]
        exact Hints.factored t p.factors T.ds hints
      intro y one low bound
      have cost (j : ℕ) (hj : j < (gathered (Erdos1020.Symbolic.target (Parameters.exactInputs m r))
          (reversed Gate.bank) T.layout (Hints.atSite t p.factors T.ds hints)).length) :
          |y j| ≤ (Score.get T.caps j : ℝ) := by
        rw [c.caps]
        simp only [gathered,List.length_map,Array.length_toList,c.columns] at hj
        exact bound j hj
      rw [← c.den] at low
      have positive : 0 < T.den := by rw [c.den]; exact den_pos _ _
      exact Ceiling.final positive rel one low cost ok
    contradiction
  contradiction

def Regrouped (a : Wire.Area) (z : Region) (l : Layout) : Prop :=
  ∃ rows, converted a z = some rows ∧ (flatten rows).Perm (restore l)

/-- This separate structural hypothesis does not ask for a sign or for
any real comparison. The compiler and its hash tables are absent. -/
theorem Separates.excludes (neg : Separates m r z l) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (link : Regrouped (Wire.area m r) z l)
    {u : Setup ((m+1)*r-1) m r} (h : Admissible u z) : False := by
  obtain ⟨rows,form,perm⟩ := link
  obtain ⟨w,fac,sign⟩ := neg
  have pos := positive_program hm hr rfl h (Certificate.readAt w) fac
  have small := sign _ (constant_one u z) (lower_variance h) (charge_bound h)
  rw [← converted_ok hm hr form,← by_row] at pos
  rw [← by_column] at small
  exact pos.not_gt ((perm.map _).sum_eq.trans_lt small)

theorem regrouped_of_active (h : active a z = some l) : Regrouped a z l := by
  obtain ⟨rows,e,c⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨rows,e,(checked_layout c).2⟩

#print axioms Matches.sign
#print axioms Separates.excludes
#print axioms regrouped_of_active
end Erdos1020.Slice.SignWitness.Replay
