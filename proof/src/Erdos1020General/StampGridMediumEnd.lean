import Erdos1020General.StampGridMediumProof0000
import Erdos1020General.StampGridMediumProof0100
import Erdos1020General.StampGridMediumProof0200
import Erdos1020General.StampGridMediumProof0300
import Erdos1020General.StampGridMediumProof0400
import Erdos1020General.StampGridMediumProof0500
import Erdos1020General.StampGridMediumProof0600
import Erdos1020General.StampGridMediumProof0700
import Erdos1020General.StampGridMediumProof0701
import Erdos1020General.StampGridMediumProof0702
import Erdos1020General.StampGridMediumProof0703
import Erdos1020General.StampGridMediumProof0800
import Erdos1020General.StampGridMediumProof0900
import Erdos1020General.StampGridMediumProof1000
import Erdos1020General.StampGridMediumProof1001
import Erdos1020General.StampGridMediumProof1002
import Erdos1020General.StampGridMediumProof1003
import Erdos1020General.StampGridMediumProof1100
import Erdos1020General.StampGridMediumProof1200

/-! Generated row data for grid-medium. -/
namespace Erdos1020.Stamp.GridMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section0 : Pocket.Fast.Batch :=
  block0000

theorem reuse0 : Port .corner .medium prior CornerMedium.root 0 .grid .medium nextId s 0 16 189 section0 := by
  unfold section0
  with_reducible_and_instances exact proof0000

theorem part0 : Interval .grid .medium pal s 0 16 189 section0 := Port.done reuse0 CornerMedium.accounts.1 (by decide +kernel)
    (Common.frontAll.exchange (Common.frontAt .corner .medium)
      (Common.frontAt .grid .medium) agree_edges) old fresh

def section1 : Pocket.Fast.Batch :=
  block0100

theorem reuse1 : Port .corner .medium prior CornerMedium.root 16 .grid .medium nextId s 16 34 74 section1 := by
  unfold section1
  with_reducible_and_instances exact proof0100

theorem part1 : Interval .grid .medium pal s 16 34 74 section1 := Port.done reuse1 CornerMedium.accounts.1 (by decide +kernel)
    (Common.countChecks.exchange (Common.traceAt .corner (z := .medium) rfl)
      (Common.traceAt .grid (z := .medium) rfl) agree_ratesOnly) old fresh

def section2 : Pocket.Fast.Batch :=
  block0200

theorem part2 : Interval .grid .medium pal s 50 1 3 section2 := by
  unfold section2
  with_reducible_and_instances exact proof0200

def section3 : Pocket.Fast.Batch :=
  block0300

theorem reuse3 : Port .corner .medium prior CornerMedium.root 51 .grid .medium nextId s 51 120 729 section3 := by
  unfold section3
  with_reducible_and_instances exact proof0300

theorem part3 : Interval .grid .medium pal s 51 120 729 section3 := Port.done reuse3 CornerMedium.accounts.1 (by decide +kernel)
    (Common.middleChecks.exchange (Common.traceAt .corner (z := .medium) rfl)
      (Common.traceAt .grid (z := .medium) rfl) agree_ratesOnly) old fresh

def section4 : Pocket.Fast.Batch :=
  block0400

theorem part4 : Interval .grid .medium pal s 171 9 48 section4 := by
  unfold section4
  with_reducible_and_instances exact proof0400

def section5 : Pocket.Fast.Batch :=
  block0500

theorem reuse5 : Port .corner .medium prior CornerMedium.root 180 .grid .medium nextId s 180 54 354 section5 := by
  unfold section5
  with_reducible_and_instances exact proof0500

theorem part5 : Interval .grid .medium pal s 180 54 354 section5 := Port.done reuse5 CornerMedium.accounts.1 (by decide +kernel)
    (Common.lastChecks.exchange (Common.traceAt .corner (z := .medium) rfl)
      (Common.traceAt .grid (z := .medium) rfl) agree_ratesOnly) old fresh

def section6 : Pocket.Fast.Batch :=
  block0600

theorem part6 : Interval .grid .medium pal s 234 130 260 section6 := by
  unfold section6
  with_reducible_and_instances exact proof0600

def section7 : Pocket.Fast.Batch :=
  ((block0700 ++ block0701) ++ (block0702 ++ block0703))

theorem reuse7 : Port .corner .medium prior CornerMedium.root 364 .grid .medium nextId s 364 2046 9283 section7 := by
  unfold section7
  with_reducible_and_instances exact (Port.join (Port.join proof0700 proof0701 rfl rfl) (Port.join proof0702 proof0703 rfl rfl) rfl rfl)

theorem part7 : Interval .grid .medium pal s 364 2046 9283 section7 := Port.done reuse7 CornerMedium.accounts.1 (by decide +kernel)
    (Common.baseAll.exchange (Common.coreAt .corner .medium)
      (Common.coreAt .grid .medium) agree_centralVars) old fresh

def section8 : Pocket.Fast.Batch :=
  block0800

theorem reuse8 : Port .corner .medium prior CornerMedium.root 2410 .grid .medium nextId s 2410 76 201 section8 := by
  unfold section8
  with_reducible_and_instances exact proof0800

theorem part8 : Interval .grid .medium pal s 2410 76 201 section8 := Port.done reuse8 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endFirst.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .grid (z := .medium) rfl) agree_centralVars) old fresh

def section9 : Pocket.Fast.Batch :=
  block0900

theorem reuse9 : Port .corner .medium prior CornerMedium.root 2486 .grid .medium nextId s 2486 1 1 section9 := by
  unfold section9
  with_reducible_and_instances exact proof0900

theorem part9 : Interval .grid .medium pal s 2486 1 1 section9 := Port.done reuse9 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endAmplitude.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .grid (z := .medium) rfl) agree_measured) old fresh

def section10 : Pocket.Fast.Batch :=
  ((block1000 ++ block1001) ++ (block1002 ++ block1003))

theorem reuse10 : Port .corner .medium prior CornerMedium.root 2487 .grid .medium nextId s 2487 2663 9204 section10 := by
  unfold section10
  with_reducible_and_instances exact (Port.join (Port.join proof1000 proof1001 rfl rfl) (Port.join proof1002 proof1003 rfl rfl) rfl rfl)

theorem part10 : Interval .grid .medium pal s 2487 2663 9204 section10 := Port.done reuse10 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endMain.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .grid (z := .medium) rfl) agree_centralVars) old fresh

def section11 : Pocket.Fast.Batch :=
  block1100

theorem reuse11 : Port .corner .medium prior CornerMedium.root 5150 .grid .medium nextId s 5150 56 168 section11 := by
  unfold section11
  with_reducible_and_instances exact proof1100

theorem part11 : Interval .grid .medium pal s 5150 56 168 section11 := Port.done reuse11 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endRate.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .grid (z := .medium) rfl) agree_ratesOnly) old fresh

def section12 : Pocket.Fast.Batch :=
  block1200

theorem reuse12 : Port .corner .medium prior CornerMedium.root 5206 .grid .medium nextId s 5206 343 672 section12 := by
  unfold section12
  with_reducible_and_instances exact proof1200

theorem part12 : Interval .grid .medium pal s 5206 343 672 section12 := Port.done reuse12 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endLast.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .grid (z := .medium) rfl) agree_centralVars) old fresh

def root : Pocket.Fast.Batch :=
  (((section0 ++ (section1 ++ section2)) ++ (section3 ++ (section4 ++ section5))) ++ ((section6 ++ (section7 ++ section8)) ++ ((section9 ++ section10) ++ (section11 ++ section12))))

theorem accounts : Interval .grid .medium pal s 0 5549 21186 root := by
  unfold root
  with_reducible_and_instances exact (Interval.join (Interval.join (Interval.join part0 (Interval.join part1 part2 rfl) rfl) (Interval.join part3 (Interval.join part4 part5 rfl) rfl) rfl) (Interval.join (Interval.join part6 (Interval.join part7 part8 rfl) rfl) (Interval.join (Interval.join part9 part10 rfl) (Interval.join part11 part12 rfl) rfl) rfl) rfl)

theorem aligned : Aligned .grid .medium t := Interval.finish accounts nrows ncells

theorem shared : Atlas.Shared .grid .medium t := Atlas.share accounts nrows ncells

#print axioms accounts
#print axioms aligned
#print axioms shared
end Erdos1020.Stamp.GridMedium
