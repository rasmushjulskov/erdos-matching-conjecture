import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 23 entries and 4113 terms before sharing.

def l13_0 := line [2449514497,2483044354,369127455]

theorem piece13_0 : piece 4 .middle pal ((pick bulk .grid .middle 13).getD []) 0 3 l13_0 = true := by decide +kernel

def l13_3 := line [2516992004,805355538,838934560,1946292265,2550300675,2583961611]

theorem piece13_3 : piece 4 .middle pal ((pick bulk .grid .middle 13).getD []) 3 6 l13_3 = true := by decide +kernel

def l13_9 := line [2617266186,2651013125,872554529,2684362758]

theorem piece13_9 : piece 4 .middle pal ((pick bulk .grid .middle 13).getD []) 9 4 l13_9 = true := by decide +kernel

def l13_13 := line [2717929479,2751676429,2785472524,2818646030,2852163599,2885709840,2919284753,906002467,2382385194,2952814635]

theorem piece13_13 : piece 4 .middle pal ((pick bulk .grid .middle 13).getD []) 13 10 l13_13 = true := by decide +kernel

def u13 : Pocket.Fast.Batch := [((l13_0 ++ l13_3) ++ (l13_9 ++ l13_13))]

theorem a13 : Numbered s 13 1 23 u13 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r13 : check bulk .grid .middle pal 13 u13 = true :=
  from_pieces (piece_join (piece_join piece13_0 piece13_3 rfl) (piece_join piece13_9 piece13_13 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b13 : Interval .grid .middle pal s 13 1 23 u13 :=
  Interval.direct r13 a13

def block0001 : Pocket.Fast.Batch :=
  u13

theorem proof0001 : Interval .grid .middle pal s 13 1 23 block0001 := by
  unfold block0001
  with_reducible_and_instances exact b13

#print axioms proof0001
end Erdos1020.Stamp.GridMiddle
