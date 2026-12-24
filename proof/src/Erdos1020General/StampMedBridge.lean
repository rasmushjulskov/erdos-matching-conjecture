import Erdos1020General.StampDone
import Erdos1020General.StampMedEnd
import Erdos1020General.StampMedSavedLink

/-! Join the shared row proof to the individual proofs of strict
separation in the medium corner. -/

namespace Erdos1020.Stamp.Archive.Medium
open Symbolic Erdos1020.Domains Slice.Traces.Moments Erdos1020.Dyad

theorem aligned : Aligned .corner .medium layout := link.symm ▸ CornerMedium.aligned

theorem done {p : Spot} (e : p.area = .corner)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r .medium layout) :
    Pocket.Done .medium p := by
  have b : Aligned p.area .medium layout := by rw [e]; exact aligned
  exact b.done s

theorem via {p : Spot} {t : Layout} (e : p.area = .corner)
    (ident : t = layout)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r .medium t) :
    Pocket.Done .medium p := by
  subst t
  exact done e s

theorem count : (group .medium .corner).length = 430 := by decide +kernel

#print axioms aligned
#print axioms done
#print axioms via
#print axioms count
end Erdos1020.Stamp.Archive.Medium
