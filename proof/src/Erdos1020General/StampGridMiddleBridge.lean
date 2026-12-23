import Erdos1020General.StampGridMiddleEnd
import Erdos1020General.StampGridMiddleSavedLink

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .grid .middle Archive.FromGridMiddle.layout := by
  rw [Archive.FromGridMiddle.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .middle = .grid)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .middle Archive.FromGridMiddle.layout) :
    Pocket.Done .middle p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.GridMiddle
