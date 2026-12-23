import Erdos1020General.StampGridLargeEnd
import Erdos1020General.StampGridLargeSavedLink

/-! Generated row data for grid-large. -/
namespace Erdos1020.Stamp.GridLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .grid .large Archive.FromGridLarge.layout := by
  rw [Archive.FromGridLarge.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .large = .grid)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .large Archive.FromGridLarge.layout) :
    Pocket.Done .large p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.GridLarge
