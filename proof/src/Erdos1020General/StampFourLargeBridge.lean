import Erdos1020General.StampFourLargeEnd
import Erdos1020General.StampFourLargeSavedLink

/-! Generated row data for four-large. -/
namespace Erdos1020.Stamp.FourLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .four .large Archive.FromFourLarge.layout := by
  rw [Archive.FromFourLarge.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .large = .four)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .large Archive.FromFourLarge.layout) :
    Pocket.Done .large p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.FourLarge
