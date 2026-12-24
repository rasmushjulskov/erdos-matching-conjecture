import Erdos1020General.StampGridFarEnd
import Erdos1020General.StampGridFarSavedLink

/-! Generated row data for grid-far. -/
namespace Erdos1020.Stamp.GridFar
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .grid .far Archive.FromGridFar.layout := by
  rw [Archive.FromGridFar.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .far = .grid)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .far Archive.FromGridFar.layout) :
    Pocket.Done .far p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.GridFar
