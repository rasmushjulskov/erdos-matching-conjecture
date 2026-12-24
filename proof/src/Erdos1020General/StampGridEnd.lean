import Erdos1020General.StampTransfer
import Erdos1020General.StampGridProof00
import Erdos1020General.StampGridProof01
import Erdos1020General.StampGridProof02
import Erdos1020General.StampGridProof03
import Erdos1020General.StampGridProof04
import Erdos1020General.StampGridProof05
import Erdos1020General.StampGridProof06
import Erdos1020General.StampGridProof07
import Erdos1020General.StampGridProof08
import Erdos1020General.StampGridProof09
import Erdos1020General.StampGridProof10
import Erdos1020General.StampGridProof11
import Erdos1020General.StampGridProof12
import Erdos1020General.StampGridProof13
import Erdos1020General.StampGridProof14
import Erdos1020General.StampGridProof15
import Erdos1020General.StampGridProof16

/-! Generated literals for the low region and the grid area. -/
namespace Erdos1020.Stamp.GridLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

theorem accounts : Span .grid .low pal s 0 2192 9732 :=
  (Span.join (Span.join (Span.join (Span.join group0 group1 rfl) (Span.join group2 group3 rfl) rfl) (Span.join (Span.join group4 group5 rfl) (Span.join group6 group7 rfl) rfl) rfl) (Span.join (Span.join (Span.join group8 group9 rfl) (Span.join group10 group11 rfl) rfl) (Span.join (Span.join group12 group13 rfl) (Span.join group14 (Span.join group15 group16 rfl) rfl) rfl) rfl) rfl)

theorem aligned : Aligned .grid .low t :=
  Print.finish accounts nrows ncells

theorem alignedX : Aligned .x .low t :=
  strip accounts nrows ncells (Or.inl rfl)

theorem alignedY : Aligned .y .low t :=
  strip accounts nrows ncells (Or.inr rfl)

#print axioms accounts
#print axioms aligned
#print axioms alignedX
#print axioms alignedY
end Erdos1020.Stamp.GridLow
