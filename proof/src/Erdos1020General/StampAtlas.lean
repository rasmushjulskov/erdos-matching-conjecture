import Erdos1020General.StampGridMiddleBridge
import Erdos1020General.StampGridFarBridge
import Erdos1020General.StampCornerLowBridge
import Erdos1020General.StampFourLowBridge
import Erdos1020General.StampFourMiddleBridge
import Erdos1020General.StampFourFarBridge
import Erdos1020General.StampCornerMiddleBridge
import Erdos1020General.StampGridSmallBridge
import Erdos1020General.StampFourSmallBridge
import Erdos1020General.StampYSmallBridge
import Erdos1020General.StampCornerSmallBridge
import Erdos1020General.StampGridMediumBridge
import Erdos1020General.StampFourMediumBridge
import Erdos1020General.StampYMediumBridge
import Erdos1020General.StampGridLargeBridge
import Erdos1020General.StampFourLargeBridge
import Erdos1020General.StampYLargeBridge
import Erdos1020General.StampCornerLargeBridge
import Erdos1020General.StampCatalog

/-! All twenty representative layouts, with their kernel-checked row proofs. -/
namespace Erdos1020.Stamp.Atlas
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad

def catalog : Catalog where
  gridMiddle := ⟨Archive.FromGridMiddle.layout,GridMiddle.packed⟩
  gridFar := ⟨Archive.FromGridFar.layout,GridFar.packed⟩
  cornerLow := ⟨Archive.FromCornerLow.layout,CornerLow.packed⟩
  fourLow := ⟨Archive.FromFourLow.layout,FourLow.packed⟩
  fourMiddle := ⟨Archive.FromFourMiddle.layout,FourMiddle.packed⟩
  fourFar := ⟨Archive.FromFourFar.layout,FourFar.packed⟩
  cornerMiddle := ⟨Archive.FromCornerMiddle.layout,CornerMiddle.packed⟩
  gridSmall := ⟨Archive.FromGridSmall.layout,GridSmall.packed⟩
  fourSmall := ⟨Archive.FromFourSmall.layout,FourSmall.packed⟩
  ySmall := ⟨Archive.FromYSmall.layout,YSmall.packed⟩
  cornerSmall := ⟨Archive.FromCornerSmall.layout,CornerSmall.packed⟩
  gridMedium := ⟨Archive.FromGridMedium.layout,GridMedium.packed⟩
  fourMedium := ⟨Archive.FromFourMedium.layout,FourMedium.packed⟩
  yMedium := ⟨Archive.FromYMedium.layout,YMedium.packed⟩
  gridLarge := ⟨Archive.FromGridLarge.layout,GridLarge.packed⟩
  fourLarge := ⟨Archive.FromFourLarge.layout,FourLarge.packed⟩
  yLarge := ⟨Archive.FromYLarge.layout,YLarge.packed⟩
  cornerLarge := ⟨Archive.FromCornerLarge.layout,CornerLarge.packed⟩

theorem tables : Correct catalog.layouts := catalog.tables
theorem reordered : Correct catalog.current := catalog.reordered

theorem using_signs (s : Signs catalog.layouts) : AnalyticInput :=
  catalog.using_signs s

theorem using_bytes (s : Pieces.Bytes Pieces.book (build catalog.current)) : Problem :=
  catalog.using_bytes s

theorem using_subset {c : Trim.Chart} (p : Trim.Proven c)
    (s : Pieces.Signs catalog.layouts c Pieces.book) : Problem :=
  catalog.using_subset p s

#print axioms tables
#print axioms reordered
#print axioms using_signs
#print axioms using_bytes
#print axioms using_subset
end Erdos1020.Stamp.Atlas
