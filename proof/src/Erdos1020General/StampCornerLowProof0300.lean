import Erdos1020General.StampCornerLowBase

/-! Generated row data for corner-low. -/
namespace Erdos1020.Stamp.CornerLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 18 rows, 42 entries and 540 terms before sharing.

def u2174 : Pocket.Fast.Batch := [line [36842962944,4],line [3,36842868782],line [11,36842852397],line [36842999812,52],line [57,36842995715],line [36842946612,74],line [36876984320,3758182404],line [3758161923,36876525614],line [3758145547,36876509229],line [36876779524,3758153780],line [3758145593,36876836867],line [36876783668,3758125130],line [36910022656,36943810564,3758149684],line [3758141497,36943867907,36909957166],line [3758112832,36943699979,36909940781],line [36910059524,36943831092,3758121034],line [3758104649,36943765561,36910063619],line [36910002228,36943614026,3758104671]]

theorem a2174 : Numbered s 2174 18 42 u2174 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2174 : check bulk .corner .low pal 2174 u2174 = true :=
  by decide +kernel

theorem b2174 : Interval .corner .low pal s 2174 18 42 u2174 :=
  Interval.direct r2174 a2174

def block0300 : Pocket.Fast.Batch :=
  u2174

theorem proof0300 : Interval .corner .low pal s 2174 18 42 block0300 := by
  unfold block0300
  with_reducible_and_instances exact b2174

#print axioms proof0300
end Erdos1020.Stamp.CornerLow
