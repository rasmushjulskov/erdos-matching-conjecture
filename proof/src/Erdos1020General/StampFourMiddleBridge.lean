import Erdos1020General.StampFourMiddleEnd
import Erdos1020General.StampFourMiddleSavedLink

/-! Generated row data for four-middle. -/
namespace Erdos1020.Stamp.FourMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .four .middle Archive.FromFourMiddle.layout := by
  rw [Archive.FromFourMiddle.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .middle = .four)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .middle Archive.FromFourMiddle.layout) :
    Pocket.Done .middle p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.FourMiddle
