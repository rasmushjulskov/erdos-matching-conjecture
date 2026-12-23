import Erdos1020General.StampGridFarBase

/-! Generated row data for grid-far. -/
namespace Erdos1020.Stamp.GridFar
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 12 rows, 118 entries and 904 terms before sharing.

def u0 : Pocket.Fast.Batch := [line [16385,33587202,67305476,101134339,134262789,167800838,201351175],line [235364356,268476434,302333955,335679499,369156106,20488,402673673,67371021,101183500,134287374,167804943,201359376,436252689,469884947,503328788],line [536879135,570658834,604069920,637796389,637833249,235421709,302309388,335626264,369131543,16405,671100950,67436570,101208089,134299675,167796764,201359389,436248606,704888866,738213923,771784740,704778278,738205735],line [369135647,805376018,839012384,872607785,872529953,235417613,302305292,335622168,369127447,67432474,101203993,134295579,167792668,201355293,436244510,469905442,906010659,402665508,16424,905981994],line [235360260,302329859,335675403,369152010,67366925,101179404,134283278,167800847,201355280,33579025,16427],line [235413517,302301196,335618072,369123351,67428378,101199897,134291483,167788572,201351197,33562654,16428],line [939778048,973459460,1006759982,1040433197],line [1073758213,1107370031],line [1141108736,1174818820,1207992366],line [1241616432,1275088945],line [1308737584,1241554994,1275088947],line [1342189599,1375993874,1409380384,637886505,1443164193,1476628493,1510440972,1543602200,1577107479,1610682394,1644490777,1677856795,1711321116,1744850973,1778417694,1811959843,738201642,12332]]

theorem a0 : Numbered s 0 12 118 u0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r0 : check bulk .grid .far pal 0 u0 = true :=
  by decide +kernel

theorem b0 : Interval .grid .far pal s 0 12 118 u0 :=
  Interval.direct r0 a0

-- 1 rows, 23 entries and 2664 terms before sharing.

def l12_0 := line [1845538817,1879060482,369131551,1912938500,805371922,839008288,1946370089,1980243971]

theorem piece12_0 : piece 4 .far pal ((pick bulk .grid .far 12).getD []) 0 8 l12_0 = true := by decide +kernel

def l12_8 := line [2013380619,2046869514,2080526341,872525857,2113974278,2147491847,2181406733]

theorem piece12_8 : piece 4 .far pal ((pick bulk .grid .far 12).getD []) 8 7 l12_8 = true := by decide +kernel

def l12_15 := line [2214793228,2248409102,2281709583,2315313168,2348830737,906006563,2382389290,2415939627]

theorem piece12_15 : piece 4 .far pal ((pick bulk .grid .far 12).getD []) 15 8 l12_15 = true := by decide +kernel

def u12 : Pocket.Fast.Batch := [(l12_0 ++ (l12_8 ++ l12_15))]

theorem a12 : Numbered s 12 1 23 u12 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r12 : check bulk .grid .far pal 12 u12 = true :=
  from_pieces (piece_join piece12_0 (piece_join piece12_8 piece12_15 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b12 : Interval .grid .far pal s 12 1 23 u12 :=
  Interval.direct r12 a12

-- 1 rows, 23 entries and 1999 terms before sharing.

def l13_0 := line [2449506305,2483052546,369127455,2517012484,805367826,839004192,1946365993,2550267907,2583937035,2617270282]

theorem piece13_0 : piece 4 .far pal ((pick bulk .grid .far 13).getD []) 0 10 l13_0 = true := by decide +kernel

def l13_10 := line [2651013125,872521761,2684362758,2717945863,2751762445,2785562636,2818674702,2852167695,2885718032,2919288849,906002467,2382385194,2952814635]

theorem piece13_10 : piece 4 .far pal ((pick bulk .grid .far 13).getD []) 10 13 l13_10 = true := by decide +kernel

def u13 : Pocket.Fast.Batch := [(l13_0 ++ l13_10)]

theorem a13 : Numbered s 13 1 23 u13 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r13 : check bulk .grid .far pal 13 u13 = true :=
  from_pieces (piece_join piece13_0 piece13_10 rfl) (by decide +kernel) (by decide +kernel)

theorem b13 : Interval .grid .far pal s 13 1 23 u13 :=
  Interval.direct r13 a13

def block0000 : Pocket.Fast.Batch :=
  (u0 ++ (u12 ++ u13))

theorem proof0000 : Interval .grid .far pal s 0 14 164 block0000 := by
  unfold block0000
  with_reducible_and_instances exact (Interval.join b0 (Interval.join b12 b13 rfl) rfl)

#print axioms proof0000
end Erdos1020.Stamp.GridFar
