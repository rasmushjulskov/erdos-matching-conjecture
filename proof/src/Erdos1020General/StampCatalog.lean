import Erdos1020General.StampOrderLow
import Erdos1020General.StampOrderMedium
import Erdos1020General.StampInstalled
import Erdos1020General.StampListFull

/-! Assemble the thirty groups from the twenty representatives once their identities are proved. -/
namespace Erdos1020.Stamp.Atlas
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

theorem medium : Shared .corner .medium Archive.Medium.layout := by
  intro b e
  cases b with
  | corner => exact Archive.Medium.aligned
  | _ => contradiction

structure Entry (a : Wire.Area) (z : Region) where
  table : Layout
  correct : Shared a z table

structure Catalog where
  gridMiddle : Entry .grid .middle
  gridFar : Entry .grid .far
  cornerLow : Entry .corner .low
  fourLow : Entry .four .low
  fourMiddle : Entry .four .middle
  fourFar : Entry .four .far
  cornerMiddle : Entry .corner .middle
  gridSmall : Entry .grid .small
  fourSmall : Entry .four .small
  ySmall : Entry .y .small
  cornerSmall : Entry .corner .small
  gridMedium : Entry .grid .medium
  fourMedium : Entry .four .medium
  yMedium : Entry .y .medium
  gridLarge : Entry .grid .large
  fourLarge : Entry .four .large
  yLarge : Entry .y .large
  cornerLarge : Entry .corner .large

namespace Catalog
variable (s : Catalog)

def layouts : Layouts
  | .four,.low => s.fourLow.table
  | .grid,.low => Archive.Low.layout
  | .corner,.low => s.cornerLow.table
  | .four,.middle => s.fourMiddle.table
  | .grid,.middle => s.gridMiddle.table
  | .corner,.middle => s.cornerMiddle.table
  | .four,.far => s.fourFar.table
  | .grid,.far => s.gridFar.table
  | .four,.small => s.fourSmall.table
  | .grid,.small => s.gridSmall.table
  | .y,.small => s.ySmall.table
  | .corner,.small => s.cornerSmall.table
  | .four,.medium => s.fourMedium.table
  | .grid,.medium => s.gridMedium.table
  | .y,.medium => s.yMedium.table
  | .corner,.medium => Archive.Medium.layout
  | .four,.large => s.fourLarge.table
  | .grid,.large => s.gridLarge.table
  | .y,.large => s.yLarge.table
  | .corner,.large => s.cornerLarge.table
  | _,_ => Archive.Low.layout

theorem tables : Correct s.layouts := by
  intro z hz a ha
  cases z with
  | high => contradiction
  | low =>
    cases a with
    | four => exact s.fourLow.correct
    | grid => exact Atlas.low
    | x => exact absurd ha (by decide +kernel)
    | y => exact absurd ha (by decide +kernel)
    | corner => exact s.cornerLow.correct
  | middle =>
    cases a with
    | four => exact s.fourMiddle.correct
    | grid => exact s.gridMiddle.correct
    | x => exact absurd ha (by decide +kernel)
    | y => exact absurd ha (by decide +kernel)
    | corner => exact s.cornerMiddle.correct
  | far =>
    cases a with
    | four => exact s.fourFar.correct
    | grid => exact s.gridFar.correct
    | x => exact absurd ha (by decide +kernel)
    | y => exact absurd ha (by decide +kernel)
    | corner => exact absurd ha (by decide +kernel)
  | small =>
    cases a with
    | four => exact s.fourSmall.correct
    | grid => exact s.gridSmall.correct
    | x => exact absurd ha (by decide +kernel)
    | y => exact s.ySmall.correct
    | corner => exact s.cornerSmall.correct
  | medium =>
    cases a with
    | four => exact s.fourMedium.correct
    | grid => exact s.gridMedium.correct
    | x => exact absurd ha (by decide +kernel)
    | y => exact s.yMedium.correct
    | corner => exact medium
  | large =>
    cases a with
    | four => exact s.fourLarge.correct
    | grid => exact s.gridLarge.correct
    | x => exact absurd ha (by decide +kernel)
    | y => exact s.yLarge.correct
    | corner => exact s.cornerLarge.correct

def current : Layouts
  | .grid,.low => Archive.CurrentLow.layout
  | .corner,.medium => Archive.CurrentMedium.layout
  | a,z => s.layouts a z

theorem compatible (a : Wire.Area) (z : Region) :
    Exchange (s.layouts a z) (s.current a z) := by
  unfold current
  split
  · exact Archive.CurrentLow.same_ordered
  · exact Archive.CurrentMedium.same_ordered
  · exact ⟨rfl,rfl⟩

theorem reordered : Correct s.current := by
  intro z hz a ha b hb
  exact Exchange.aligned (s.compatible a z) (s.tables z hz a ha b hb)

theorem using_signs (p : Signs s.layouts) : AnalyticInput := s.tables.complete p

theorem using_bytes (p : Pieces.Bytes Pieces.book (build s.current)) : Problem := by
  obtain ⟨_,accept⟩ := Pieces.regroup.mp p
  exact s.reordered.problem accept

theorem using_subset {c : Trim.Chart} (p : Trim.Proven c)
    (g : Pieces.Signs s.layouts c Pieces.book) : Problem :=
  (Pieces.via_signs p s.tables g).problem

#print axioms tables
#print axioms compatible
#print axioms reordered
#print axioms using_signs
#print axioms using_bytes
#print axioms using_subset
end Catalog
end Erdos1020.Stamp.Atlas
