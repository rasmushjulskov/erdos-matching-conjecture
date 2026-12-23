import Erdos1020General.StampDone
import Erdos1020General.StampSavedLink

/-! One explicit layout suffices for all three low groups. A numerical
proof at any one piece need only supply its separating inequality. -/

namespace Erdos1020.Stamp.Archive.Low
open Symbolic Erdos1020.Domains Slice.Traces.Moments Erdos1020.Dyad

theorem aligned : Aligned .grid .low layout := link.symm ▸ GridLow.aligned
theorem alignedX : Aligned .x .low layout := link.symm ▸ GridLow.alignedX
theorem alignedY : Aligned .y .low layout := link.symm ▸ GridLow.alignedY

theorem done {p : Spot} (e : GridLow.included p.area = true)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r .low layout) :
    Pocket.Done .low p := by
  rw [link] at s
  exact GridLow.done e s

theorem via {p : Spot} {t : Layout} (e : GridLow.included p.area = true)
    (ident : t = layout)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r .low t) :
    Pocket.Done .low p := by
  subst t
  exact done e s

#print axioms aligned
#print axioms alignedX
#print axioms alignedY
#print axioms done
#print axioms via
end Erdos1020.Stamp.Archive.Low
