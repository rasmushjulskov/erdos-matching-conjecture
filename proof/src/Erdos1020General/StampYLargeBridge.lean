import Erdos1020General.StampYLargeEnd
import Erdos1020General.StampYLargeSavedLink

/-! Generated row data for y-large. -/
namespace Erdos1020.Stamp.YLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .y .large Archive.FromYLarge.layout := by
  rw [Archive.FromYLarge.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .large = .y)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .large Archive.FromYLarge.layout) :
    Pocket.Done .large p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.YLarge
