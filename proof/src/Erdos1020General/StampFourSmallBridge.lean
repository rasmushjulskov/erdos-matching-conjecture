import Erdos1020General.StampFourSmallEnd
import Erdos1020General.StampFourSmallSavedLink

/-! Generated row data for four-small. -/
namespace Erdos1020.Stamp.FourSmall
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

theorem packed : Atlas.Shared .four .small Archive.FromFourSmall.layout := by
  rw [Archive.FromFourSmall.link]
  exact shared

theorem done {p : Dyad.Spot} (e : Atlas.root p.area .small = .four)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Dyad.Applies p m r →
      Strict m r .small Archive.FromFourSmall.layout) :
    Pocket.Done .small p :=
  Aligned.done (packed _ e) s

#print axioms packed
#print axioms done
end Erdos1020.Stamp.FourSmall
