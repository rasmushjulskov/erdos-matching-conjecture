import Erdos1020General.StampGridLargeProof0000
import Erdos1020General.StampGridLargeProof0100
import Erdos1020General.StampGridLargeProof0101
import Erdos1020General.StampGridLargeProof0102
import Erdos1020General.StampGridLargeProof0200
import Erdos1020General.StampGridLargeProof0201
import Erdos1020General.StampGridLargeProof0202
import Erdos1020General.StampGridLargeProof0203
import Erdos1020General.StampGridLargeProof0300
import Erdos1020General.StampGridLargeProof0400
import Erdos1020General.StampGridLargeProof0500
import Erdos1020General.StampGridLargeProof0501
import Erdos1020General.StampGridLargeProof0502
import Erdos1020General.StampGridLargeProof0503
import Erdos1020General.StampGridLargeProof0600
import Erdos1020General.StampGridLargeProof0700

/-! Generated row data for grid-large. -/
namespace Erdos1020.Stamp.GridLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section0 : Pocket.Fast.Batch :=
  block0000

theorem reuse0 : Port .corner .medium prior CornerMedium.root 0 .grid .large nextId s 0 16 189 section0 := by
  unfold section0
  with_reducible_and_instances exact proof0000

theorem part0 : Interval .grid .large pal s 0 16 189 section0 := Port.done reuse0 CornerMedium.accounts.1 (by decide +kernel)
    (Common.frontAll.exchange (Common.frontAt .corner .medium)
      (Common.frontAt .grid .large) agree_edges) old fresh

def section1 : Pocket.Fast.Batch :=
  (block0100 ++ (block0101 ++ block0102))

theorem part1 : Interval .grid .large pal s 16 348 1468 section1 := by
  unfold section1
  with_reducible_and_instances exact (Interval.join proof0100 (Interval.join proof0101 proof0102 rfl) rfl)

def section2 : Pocket.Fast.Batch :=
  ((block0200 ++ block0201) ++ (block0202 ++ block0203))

theorem reuse2 : Port .corner .medium prior CornerMedium.root 364 .grid .large nextId s 364 2046 9283 section2 := by
  unfold section2
  with_reducible_and_instances exact (Port.join (Port.join proof0200 proof0201 rfl rfl) (Port.join proof0202 proof0203 rfl rfl) rfl rfl)

theorem part2 : Interval .grid .large pal s 364 2046 9283 section2 := Port.done reuse2 CornerMedium.accounts.1 (by decide +kernel)
    (Common.baseAll.exchange (Common.coreAt .corner .medium)
      (Common.coreAt .grid .large) agree_centralVars) old fresh

def section3 : Pocket.Fast.Batch :=
  block0300

theorem reuse3 : Port .corner .medium prior CornerMedium.root 2410 .grid .large nextId s 2410 76 201 section3 := by
  unfold section3
  with_reducible_and_instances exact proof0300

theorem part3 : Interval .grid .large pal s 2410 76 201 section3 := Port.done reuse3 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endFirst.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .grid (z := .large) rfl) agree_centralVars) old fresh

def section4 : Pocket.Fast.Batch :=
  block0400

theorem part4 : Interval .grid .large pal s 2486 1 1 section4 := by
  unfold section4
  with_reducible_and_instances exact proof0400

def section5 : Pocket.Fast.Batch :=
  ((block0500 ++ block0501) ++ (block0502 ++ block0503))

theorem reuse5 : Port .corner .medium prior CornerMedium.root 2487 .grid .large nextId s 2487 2663 9204 section5 := by
  unfold section5
  with_reducible_and_instances exact (Port.join (Port.join proof0500 proof0501 rfl rfl) (Port.join proof0502 proof0503 rfl rfl) rfl rfl)

theorem part5 : Interval .grid .large pal s 2487 2663 9204 section5 := Port.done reuse5 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endMain.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .grid (z := .large) rfl) agree_centralVars) old fresh

def section6 : Pocket.Fast.Batch :=
  block0600

theorem part6 : Interval .grid .large pal s 5150 56 168 section6 := by
  unfold section6
  with_reducible_and_instances exact proof0600

def section7 : Pocket.Fast.Batch :=
  block0700

theorem reuse7 : Port .corner .medium prior CornerMedium.root 5206 .grid .large nextId s 5206 343 672 section7 := by
  unfold section7
  with_reducible_and_instances exact proof0700

theorem part7 : Interval .grid .large pal s 5206 343 672 section7 := Port.done reuse7 CornerMedium.accounts.1 (by decide +kernel)
    (Common.endLast.exchange (Common.endAt .corner (z := .medium) rfl)
      (Common.endAt .grid (z := .large) rfl) agree_centralVars) old fresh

def root : Pocket.Fast.Batch :=
  (((section0 ++ section1) ++ (section2 ++ section3)) ++ ((section4 ++ section5) ++ (section6 ++ section7)))

theorem accounts : Interval .grid .large pal s 0 5549 21186 root := by
  unfold root
  with_reducible_and_instances exact (Interval.join (Interval.join (Interval.join part0 part1 rfl) (Interval.join part2 part3 rfl) rfl) (Interval.join (Interval.join part4 part5 rfl) (Interval.join part6 part7 rfl) rfl) rfl)

theorem aligned : Aligned .grid .large t := Interval.finish accounts nrows ncells

theorem shared : Atlas.Shared .grid .large t := Atlas.share accounts nrows ncells

#print axioms accounts
#print axioms aligned
#print axioms shared
end Erdos1020.Stamp.GridLarge
