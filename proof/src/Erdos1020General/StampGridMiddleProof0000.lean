import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 12 rows, 118 entries and 904 terms before sharing.

def u0 : Pocket.Fast.Batch := [line [16385,33579010,67268612,101109763,134262789,167796742,201342983],line [235319300,268472338,302346243,335691787,369156106,20488,402669577,67297293,101101580,134275086,167800847,201351184,436244497,469868563,503328788],line [536879135,570634258,604004384,637841445,637820961,235331597,302346252,335646744,369131543,16405,671100950,67346458,101093401,134291483,167796764,201359389,436248606,704892962,738205731,771784740,704770086,738201639],line [369135647,805363730,838942752,872542249,872562721,235327501,302342156,335642648,369127447,67342362,101089305,134287387,167792668,201355293,436244510,469913634,906010659,402665508,16424,905981994],line [235315204,302342147,335687691,369152010,67293197,101097484,134270990,167796751,201347088,33570833,16427],line [235323405,302338060,335638552,369123351,67338266,101085209,134283291,167788572,201351197,33562654,16428],line [939745280,973459460,1006764078,1040433197],line [1073762309,1107324975],line [1141080064,1174794244,1208016942],line [1241604144,1275088945],line [1308737584,1241546802,1275088947],line [1342189599,1375965202,1409314848,637853737,1443143713,1476571149,1510367244,1543634968,1577107479,1610776602,1644519449,1677840411,1711321116,1744850973,1778417694,1811951651,738201642,12332]]

theorem a0 : Numbered s 0 12 118 u0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r0 : check bulk .grid .middle pal 0 u0 = true :=
  by decide +kernel

theorem b0 : Interval .grid .middle pal s 0 12 118 u0 :=
  Interval.direct r0 a0

-- 1 rows, 23 entries and 2662 terms before sharing.

def l12_0 := line [1845542913,1879060482,369131551,1912922116,805359634,838938656,1946296361,1980194819]

theorem piece12_0 : piece 4 .middle pal ((pick bulk .grid .middle 12).getD []) 0 8 l12_0 = true := by decide +kernel

def l12_8 := line [2013372427,2046869514,2080460805,872558625,2113974278,2147491847,2181345293]

theorem piece12_8 : piece 4 .middle pal ((pick bulk .grid .middle 12).getD []) 8 7 l12_8 = true := by decide +kernel

def l12_15 := line [2214813708,2248359950,2281709583,2315304976,2348822545,906006563,2382389290,2415939627]

theorem piece12_15 : piece 4 .middle pal ((pick bulk .grid .middle 12).getD []) 15 8 l12_15 = true := by decide +kernel

def u12 : Pocket.Fast.Batch := [(l12_0 ++ (l12_8 ++ l12_15))]

theorem a12 : Numbered s 12 1 23 u12 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r12 : check bulk .grid .middle pal 12 u12 = true :=
  from_pieces (piece_join piece12_0 (piece_join piece12_8 piece12_15 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b12 : Interval .grid .middle pal s 12 1 23 u12 :=
  Interval.direct r12 a12

def block0000 : Pocket.Fast.Batch :=
  (u0 ++ u12)

theorem proof0000 : Interval .grid .middle pal s 0 13 141 block0000 := by
  unfold block0000
  with_reducible_and_instances exact (Interval.join b0 b12 rfl)

#print axioms proof0000
end Erdos1020.Stamp.GridMiddle
