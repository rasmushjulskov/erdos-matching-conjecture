import Erdos1020General.StampGridSmallEnd
import Erdos1020General.StampGridSmallSavedLink

/-! Generated row data for grid-small. -/
namespace Erdos1020.Stamp.GridSmall
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .grid .small Archive.FromGridSmall.layout := by
  rw [Archive.FromGridSmall.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .small = .grid)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .small Archive.FromGridSmall.layout) :
    Pocket.Done .small p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.GridSmall
