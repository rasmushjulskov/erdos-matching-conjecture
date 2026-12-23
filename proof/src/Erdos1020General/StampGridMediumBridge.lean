import Erdos1020General.StampGridMediumEnd
import Erdos1020General.StampGridMediumSavedLink

/-! Generated row data for grid-medium. -/
namespace Erdos1020.Stamp.GridMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .grid .medium Archive.FromGridMedium.layout := by
  rw [Archive.FromGridMedium.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .medium = .grid)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .medium Archive.FromGridMedium.layout) :
    Pocket.Done .medium p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.GridMedium
