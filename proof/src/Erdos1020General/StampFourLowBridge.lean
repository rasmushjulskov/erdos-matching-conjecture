import Erdos1020General.StampFourLowEnd
import Erdos1020General.StampFourLowSavedLink

/-! Generated row data for four-low. -/
namespace Erdos1020.Stamp.FourLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .four .low Archive.FromFourLow.layout := by
  rw [Archive.FromFourLow.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .low = .four)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .low Archive.FromFourLow.layout) :
    Pocket.Done .low p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.FourLow
