import Erdos1020General.StampFourMediumProof0000
import Erdos1020General.StampFourMediumProof0100
import Erdos1020General.StampFourMediumProof0200
import Erdos1020General.StampFourMediumProof0300
import Erdos1020General.StampFourMediumProof0400
import Erdos1020General.StampFourMediumProof0500
import Erdos1020General.StampFourMediumProof0600
import Erdos1020General.StampFourMediumProof0601
import Erdos1020General.StampFourMediumProof0602
import Erdos1020General.StampFourMediumProof0603
import Erdos1020General.StampFourMediumProof0700
import Erdos1020General.StampFourMediumProof0800
import Erdos1020General.StampFourMediumProof0900
import Erdos1020General.StampFourMediumProof0901
import Erdos1020General.StampFourMediumProof0902
import Erdos1020General.StampFourMediumProof0903
import Erdos1020General.StampFourMediumProof1000
import Erdos1020General.StampFourMediumProof1100

/-! Generated row data for four-medium. -/
namespace Erdos1020.Stamp.FourMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section0 : Pocket.Fast.Batch :=
  block0000

theorem reuse0 : Port .corner .medium prior CornerMedium.root 0 .four .medium nextId s 0 16 189 section0 := by
  unfold section0
  with_reducible_and_instances exact proof0000

theorem part0 : Interval .four .medium pal s 0 16 189 section0 := Port.done reuse0 CornerMedium.accounts.1 (by decide +kernel)
    (Common.frontAll.exchange (Common.frontAt .corner .medium)
      (Common.frontAt .four .medium) agree_edges) old fresh

def section1 : Pocket.Fast.Batch :=
  block0100

theorem reuse1 : Port .corner .medium prior CornerMedium.root 16 .four .medium nextId s 16 34 74 section1 := by
  unfold section1
  with_reducible_and_instances exact proof0100

theorem part1 : Interval .four .medium pal s 16 34 74 section1 := Port.done reuse1 CornerMedium.accounts.1 (by decide +kernel)
    (Common.countChecks.exchange (Common.traceAt .corner (z := .medium) rfl)
      (Common.traceAt .four (z := .medium) rfl) agree_ratesOnly) old fresh

def section2 : Pocket.Fast.Batch :=
  block0200

theorem part2 : Interval .four .medium pal s 50 1 3 section2 := by
  unfold section2
  with_reducible_and_instances exact proof0200

def section3 : Pocket.Fast.Batch :=
  block0300

theorem reuse3 : Port .corner .medium prior CornerMedium.root 51 .four .medium nextId s 51 120 729 section3 := by
  unfold section3
  with_reducible_and_instances exact proof0300

theorem part3 : Interval .four .medium pal s 51 120 729 section3 := Port.done reuse3 CornerMedium.accounts.1 (by decide +kernel)
    (Common.middleChecks.exchange (Common.traceAt .corner (z := .medium) rfl)
      (Common.traceAt .four (z := .medium) rfl) agree_ratesOnly) old fresh

def section4 : Pocket.Fast.Batch :=
  block0400

theorem part4 : Interval .four .medium pal s 171 9 48 section4 := by
  unfold section4
  with_reducible_and_instances exact proof0400

def section5 : Pocket.Fast.Batch :=
  block0500

theorem reuse5 : Port .corner .medium prior CornerMedium.root 180 .four .medium nextId s 180 54 354 section5 := by
  unfold section5
  with_reducible_and_instances exact proof0500

theorem part5 : Interval .four .medium pal s 180 54 354 section5 := Port.done reuse5 CornerMedium.accounts.1 (by decide +kernel)
    (Common.lastChecks.exchange (Common.traceAt .corner (z := .medium) rfl)
      (Common.traceAt .four (z := .medium) rfl) agree_ratesOnly) old fresh

def section6 : Pocket.Fast.Batch :=
  ((block0600 ++ block0601) ++ (block0602 ++ block0603))

theorem reuse6 : Port .corner .medium prior CornerMedium.root 364 .four .medium nextId s 234 2046 9283 section6 := by
  unfold section6
  with_reducible_and_instances exact (Port.join (Port.join proof0600 proof0601 rfl rfl) (Port.join proof0602 proof0603 rfl rfl) rfl rfl)

theorem part6 : Interval .four .medium pal s 234 2046 9283 section6 := Port.done reuse6 CornerMedium.accounts.1 (by decide +kernel)
    (Common.baseAll.exchange (Common.coreAt .corner .medium)
      (Common.coreAt .four .medium) agree_centralVars) old fresh

def section7 : Pocket.Fast.Batch :=
  block0700

theorem reuse7 : Port .corner .medium prior CornerMedium.root 2410 .four .medium nextId s 2280 76 201 section7 := by
  unfold section7
  with_reducible_and_instances exact proof0700

theorem part7 : Interval .four .medium pal s 2280 76 201 section7 := Port.done reuse7 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endFirst.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .four (z := .medium) rfl) agree_centralVars) old fresh

def section8 : Pocket.Fast.Batch :=
  block0800

theorem part8 : Interval .four .medium pal s 2356 1 1 section8 := by
  unfold section8
  with_reducible_and_instances exact proof0800

def section9 : Pocket.Fast.Batch :=
  ((block0900 ++ block0901) ++ (block0902 ++ block0903))

theorem reuse9 : Port .corner .medium prior CornerMedium.root 2487 .four .medium nextId s 2357 2663 9204 section9 := by
  unfold section9
  with_reducible_and_instances exact (Port.join (Port.join proof0900 proof0901 rfl rfl) (Port.join proof0902 proof0903 rfl rfl) rfl rfl)

theorem part9 : Interval .four .medium pal s 2357 2663 9204 section9 := Port.done reuse9 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endMain.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .four (z := .medium) rfl) agree_centralVars) old fresh

def section10 : Pocket.Fast.Batch :=
  block1000

theorem reuse10 : Port .corner .medium prior CornerMedium.root 5150 .four .medium nextId s 5020 56 168 section10 := by
  unfold section10
  with_reducible_and_instances exact proof1000

theorem part10 : Interval .four .medium pal s 5020 56 168 section10 := Port.done reuse10 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endRate.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .four (z := .medium) rfl) agree_ratesOnly) old fresh

def section11 : Pocket.Fast.Batch :=
  block1100

theorem reuse11 : Port .corner .medium prior CornerMedium.root 5206 .four .medium nextId s 5076 343 672 section11 := by
  unfold section11
  with_reducible_and_instances exact proof1100

theorem part11 : Interval .four .medium pal s 5076 343 672 section11 := Port.done reuse11 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endLast.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .four (z := .medium) rfl) agree_centralVars) old fresh

def root : Pocket.Fast.Batch :=
  (((section0 ++ (section1 ++ section2)) ++ (section3 ++ (section4 ++ section5))) ++ ((section6 ++ (section7 ++ section8)) ++ (section9 ++ (section10 ++ section11))))

theorem accounts : Interval .four .medium pal s 0 5419 20926 root := by
  unfold root
  with_reducible_and_instances exact (Interval.join (Interval.join (Interval.join part0 (Interval.join part1 part2 rfl) rfl) (Interval.join part3 (Interval.join part4 part5 rfl) rfl) rfl) (Interval.join (Interval.join part6 (Interval.join part7 part8 rfl) rfl) (Interval.join part9 (Interval.join part10 part11 rfl) rfl) rfl) rfl)

theorem aligned : Aligned .four .medium t := Interval.finish accounts nrows ncells

theorem shared : Atlas.Shared .four .medium t := Atlas.share accounts nrows ncells

#print axioms accounts
#print axioms aligned
#print axioms shared
end Erdos1020.Stamp.FourMedium
