import Erdos1020General.StampFourFarEnd
import Erdos1020General.StampFourFarSavedLink

/-! Generated row data for four-far. -/
namespace Erdos1020.Stamp.FourFar
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .four .far Archive.FromFourFar.layout := by
  rw [Archive.FromFourFar.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .far = .four)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .far Archive.FromFourFar.layout) :
    Pocket.Done .far p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.FourFar
