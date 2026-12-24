import Erdos1020General.StampMedSection0
import Erdos1020General.StampMedSection1
import Erdos1020General.StampMedSection2
import Erdos1020General.StampMedSection3

/-! Generated row data for the medium region in the two-parameter corner. -/
namespace Erdos1020.Stamp.CornerMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def root : Pocket.Fast.Batch :=
  ((section0 ++ section1) ++ (section2 ++ section3))

theorem accounts : Interval .corner .medium pal s 0 5549 21186 root :=
  (Interval.join (Interval.join part0 part1 rfl) (Interval.join part2 part3 rfl) rfl)

theorem aligned : Aligned .corner .medium t :=
  Interval.finish accounts nrows ncells

#print axioms accounts
#print axioms aligned
end Erdos1020.Stamp.CornerMedium
