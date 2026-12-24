import Erdos1020General.StampListLow
import Erdos1020General.StampListMiddle
import Erdos1020General.StampListFar
import Erdos1020General.StampListSmall
import Erdos1020General.StampListMedium
import Erdos1020General.StampListLarge

/-! Entries for the 6,061 pieces, with the original and the reduced proof interfaces. -/
namespace Erdos1020.Stamp.Pieces
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad

def book : Roster
  | a,.low => Low.entries a
  | a,.middle => Middle.entries a
  | a,.far => Far.entries a
  | a,.small => Small.entries a
  | a,.medium => Medium.entries a
  | a,.large => Large.entries a
  | _,.high => []

theorem covers : Exact book := by
  intro z hz a
  cases z with
  | high => contradiction
  | low => exact Low.agrees a
  | middle => exact Middle.agrees a
  | far => exact Far.agrees a
  | small => exact Small.agrees a
  | medium => exact Medium.agrees a
  | large => exact Large.agrees a

theorem count : (zones.flatMap fun z => areas.flatMap fun a => book a z).length = 6061 := by
  decide +kernel

/-- This also allows the tables to be proved by separate modules. -/
theorem regroup {b : Builder} : Bytes book b ↔ ∃ w, verifyWith b w = true :=
  (exact_bytes covers).trans (success_iff b)

/-- Equivalence for the unchanged verifier, including its original table computation. -/
theorem original_bytes : Bytes book setup ↔ ∃ w, verify w = true :=
  (exact_bytes covers).trans (original.trans passed_iff)

theorem problem (h : Bytes book setup) : Problem := by
  obtain ⟨_,e⟩ := original_bytes.mp h
  exact Dyad.problem e

/-- The shorter route discharges the mathematical statement directly. -/
theorem via_signs {c : Trim.Chart} {l : Atlas.Layouts}
    (h : Trim.Proven c) (a : Atlas.Correct l) (g : Signs l c book) : AnalyticInput :=
  solved covers h (use_tables covers a g)

theorem via_entries {c : Trim.Chart} (h : Trim.Proven c) (g : Reduced c book) : Problem :=
  (solved covers h g).problem

#print axioms covers
#print axioms count
#print axioms regroup
#print axioms original_bytes
#print axioms problem
#print axioms via_signs
#print axioms via_entries
end Erdos1020.Stamp.Pieces
