import Erdos1020General.StampCornerLargeEnd
import Erdos1020General.StampCornerLargeSavedLink

/-! Generated row data for corner-large. -/
namespace Erdos1020.Stamp.CornerLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .corner .large Archive.FromCornerLarge.layout := by
  rw [Archive.FromCornerLarge.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .large = .corner)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .large Archive.FromCornerLarge.layout) :
    Pocket.Done .large p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.CornerLarge
