import Erdos1020General.StampCornerSmallOrder
import Erdos1020General.StampReceipt

/-! Compatibility for a catalog filled with the issued column order. The
extension to the final catalog uses just the literal small-corner identity. -/
namespace Erdos1020.Stamp.Atlas
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad

namespace Catalog
variable (s : Catalog)

def issued : Layouts
  | .corner,.small => Archive.IssuedSmall.layout
  | a,z => s.layouts a z

variable (h : s.cornerSmall.table = Archive.FromCornerSmall.layout)
include h

theorem issued_order (a : Wire.Area) (z : Region) :
    Exchange (s.issued a z) (s.layouts a z) := by
  unfold issued
  split
  · change Exchange _ s.cornerSmall.table
    rw [h]
    exact Archive.IssuedSmall.ordered
  · exact ⟨rfl,rfl⟩

theorem issued_current (a : Wire.Area) (z : Region) :
    Exchange (s.issued a z) (s.current a z) := by
  have one := s.issued_order h a z
  have two := s.compatible a z
  exact ⟨one.palette.trans two.palette,one.columns.trans two.columns⟩

theorem issued_correct : Correct s.issued := by
  intro z hz a ha b hb
  exact (s.issued_order h a z).symm.aligned (s.tables z hz a ha b hb)

theorem issued_transfer {p : Spot} {z : Region} (u : Receipt s.issued z p) :
    Receipt s.current z p := by
  intro m r hm hr e
  exact (s.issued_current h (root p.area z) z).strict (u hm hr e)

theorem issued_read (a : Wire.Area) (z : Region) (c : Dyad.Compiled)
    (ds : List ℕ) (den : ℕ) (caps : Array ℕ) :
    (Dyad.Table.mk (s.issued a z) c ds den caps).read =
      (Dyad.Table.mk (s.current a z) c ds den caps).read :=
  (s.issued_current h a z).read ds den caps c

#print axioms issued_order
#print axioms issued_current
#print axioms issued_correct
#print axioms issued_transfer
#print axioms issued_read
end Catalog
end Erdos1020.Stamp.Atlas
