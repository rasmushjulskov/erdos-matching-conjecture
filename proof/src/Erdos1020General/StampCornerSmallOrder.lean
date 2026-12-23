import Erdos1020General.StampCornerSmallSaved
import Erdos1020General.StampOrderMedium

/-! The sign generator recognizes a column permutation from the column records.
The small and medium corner records agree, but the prices have different palettes.
Only the groups in a column move. Both sides here have the small palette. -/

namespace Erdos1020.Stamp.Archive.IssuedSmall
open Symbolic Slice.SignWitness.Replay Dyad
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

def layout : Layout := ⟨FromCornerSmall.layout.palette,Medium.layout.cols⟩

theorem columns : FromCornerSmall.layout.cols = CurrentMedium.layout.cols := rfl

theorem ordered : Exchange layout FromCornerSmall.layout :=
  exchange FromCornerSmall.layout.palette CurrentMedium.checked

theorem transfer {m r : ℕ} (h : Strict m r .small layout) :
    Strict m r .small FromCornerSmall.layout :=
  ordered.strict h

theorem equal_read (ds : List ℕ) (den : ℕ) (caps : Array ℕ) (c : Dyad.Compiled) :
    (Dyad.Table.mk layout c ds den caps).read =
      (Dyad.Table.mk FromCornerSmall.layout c ds den caps).read :=
  ordered.read ds den caps c

#print axioms columns
#print axioms ordered
#print axioms transfer
#print axioms equal_read
end Erdos1020.Stamp.Archive.IssuedSmall
