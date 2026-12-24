import Erdos1020General.StampCornerMiddleProof0000
import Erdos1020General.StampCornerMiddleProof0100
import Erdos1020General.StampCornerMiddleProof0200
import Erdos1020General.StampCornerMiddleProof0201
import Erdos1020General.StampCornerMiddleProof0202
import Erdos1020General.StampCornerMiddleProof0203

/-! Generated row data for corner-middle. -/
namespace Erdos1020.Stamp.CornerMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section0 : Pocket.Fast.Batch :=
  block0000

theorem reuse0 : Port .grid .middle prior GridMiddle.root 0 .corner .middle nextId s 0 16 189 section0 := by
  unfold section0
  with_reducible_and_instances exact proof0000

theorem part0 : Interval .corner .middle pal s 0 16 189 section0 := Port.done reuse0 GridMiddle.accounts.1 (by decide +kernel)
    (Common.frontAll.exchange (Common.frontAt .grid .middle)
      (Common.frontAt .corner .middle) agree_edges) old fresh

def section1 : Pocket.Fast.Batch :=
  block0100

theorem part1 : Interval .corner .middle pal s 16 130 260 section1 := by
  unfold section1
  with_reducible_and_instances exact proof0100

def section2 : Pocket.Fast.Batch :=
  ((block0200 ++ block0201) ++ (block0202 ++ block0203))

theorem reuse2 : Port .grid .middle prior GridMiddle.root 146 .corner .middle nextId s 146 2046 9283 section2 := by
  unfold section2
  with_reducible_and_instances exact (Port.join (Port.join proof0200 proof0201 rfl rfl) (Port.join proof0202 proof0203 rfl rfl) rfl rfl)

theorem part2 : Interval .corner .middle pal s 146 2046 9283 section2 := Port.done reuse2 GridMiddle.accounts.1 (by decide +kernel)
    (Common.baseAll.exchange (Common.coreAt .grid .middle)
      (Common.coreAt .corner .middle) agree_centralVars) old fresh

def root : Pocket.Fast.Batch :=
  (section0 ++ (section1 ++ section2))

theorem accounts : Interval .corner .middle pal s 0 2192 9732 root := by
  unfold root
  with_reducible_and_instances exact (Interval.join part0 (Interval.join part1 part2 rfl) rfl)

theorem aligned : Aligned .corner .middle t := Interval.finish accounts nrows ncells

theorem shared : Atlas.Shared .corner .middle t := Atlas.share accounts nrows ncells

#print axioms accounts
#print axioms aligned
#print axioms shared
end Erdos1020.Stamp.CornerMiddle
