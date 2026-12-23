import Erdos1020General.StampGridMiddleProof0000
import Erdos1020General.StampGridMiddleProof0001
import Erdos1020General.StampGridMiddleProof0002
import Erdos1020General.StampGridMiddleProof0003
import Erdos1020General.StampGridMiddleProof0100
import Erdos1020General.StampGridMiddleProof0101
import Erdos1020General.StampGridMiddleProof0102
import Erdos1020General.StampGridMiddleProof0103
import Erdos1020General.StampGridMiddleProof0200
import Erdos1020General.StampGridMiddleProof0201
import Erdos1020General.StampGridMiddleProof0202
import Erdos1020General.StampGridMiddleProof0203
import Erdos1020General.StampGridMiddleProof0204
import Erdos1020General.StampGridMiddleProof0205
import Erdos1020General.StampGridMiddleProof0300
import Erdos1020General.StampGridMiddleProof0400

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section0 : Pocket.Fast.Batch :=
  ((block0000 ++ block0001) ++ (block0002 ++ block0003))

theorem part0 : Interval .grid .middle pal s 0 146 449 section0 := by
  unfold section0
  with_reducible_and_instances exact (Interval.join (Interval.join proof0000 proof0001 rfl) (Interval.join proof0002 proof0003 rfl) rfl)

def section1 : Pocket.Fast.Batch :=
  ((block0100 ++ block0101) ++ (block0102 ++ block0103))

theorem reuse1 : Port .grid .low prior GridLow.root 146 .grid .middle nextId s 146 1882 8751 section1 := by
  unfold section1
  with_reducible_and_instances exact (Port.join (Port.join proof0100 proof0101 rfl rfl) (Port.join proof0102 proof0103 rfl rfl) rfl rfl)

theorem part1 : Interval .grid .middle pal s 146 1882 8751 section1 := Port.done reuse1 GridLow.origin (by decide +kernel)
    (Common.baseFirst.exchange (Common.coreAt .grid .low)
      (Common.coreAt .grid .middle) agree_constant) old fresh

def section2 : Pocket.Fast.Batch :=
  ((block0200 ++ (block0201 ++ block0202)) ++ (block0203 ++ (block0204 ++ block0205)))

theorem part2 : Interval .grid .middle pal s 2028 9 129 section2 := by
  unfold section2
  with_reducible_and_instances exact (Interval.join (Interval.join proof0200 (Interval.join proof0201 proof0202 rfl) rfl) (Interval.join proof0203 (Interval.join proof0204 proof0205 rfl) rfl) rfl)

def section3 : Pocket.Fast.Batch :=
  block0300

theorem reuse3 : Port .grid .low prior GridLow.root 2037 .grid .middle nextId s 2037 119 319 section3 := by
  unfold section3
  with_reducible_and_instances exact proof0300

theorem part3 : Interval .grid .middle pal s 2037 119 319 section3 := Port.done reuse3 GridLow.origin (by decide +kernel)
    (Common.baseNext.exchange (Common.coreAt .grid .low)
      (Common.coreAt .grid .middle) agree_constant) old fresh

def section4 : Pocket.Fast.Batch :=
  block0400

theorem part4 : Interval .grid .middle pal s 2156 36 84 section4 := by
  unfold section4
  with_reducible_and_instances exact proof0400

def root : Pocket.Fast.Batch :=
  ((section0 ++ section1) ++ (section2 ++ (section3 ++ section4)))

theorem accounts : Interval .grid .middle pal s 0 2192 9732 root := by
  unfold root
  with_reducible_and_instances exact (Interval.join (Interval.join part0 part1 rfl) (Interval.join part2 (Interval.join part3 part4 rfl) rfl) rfl)

theorem aligned : Aligned .grid .middle t := Interval.finish accounts nrows ncells

theorem shared : Atlas.Shared .grid .middle t := Atlas.share accounts nrows ncells

#print axioms accounts
#print axioms aligned
#print axioms shared
end Erdos1020.Stamp.GridMiddle
