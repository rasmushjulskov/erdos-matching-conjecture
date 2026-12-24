import Erdos1020General.StampGridBase
import Erdos1020General.StampSplit

/-! Generated literals for the low region and the grid area. -/
namespace Erdos1020.Stamp.GridLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

-- 12 rows, 118 cells, 55 distinct entries and 904 terms before sharing.
def u0 : Pocket.Fast.Batch := [line [28673,33574914,67174404,100732931,134262789,167809030,201367559],line [234954756,268476434,302071811,335597579,369147914,36872,402690057,67174413,100720652,134270990,167817231,201371664,436260881,469819411,503328788],line [536883231,570507282,604049440,637603877,637624353,234958861,302059532,335581208,369131543,28693,671109142,67186714,100700185,134271003,167817244,201371677,436248606,704679970,738213923,771776548,704716838,738209831],line [369139743,805412882,838946848,872505385,872525857,234954765,302055436,335577112,369127447,67182618,100696089,134266907,167813148,201367581,436244510,469790754,906006563,402685988,28712,905994282],line [234950660,302067715,335593483,369143818,67170317,100716556,134266894,167813135,201367568,33574929,28715],line [234950669,302051340,335573016,369123351,67178522,100691993,134262811,167809052,201363485,33570846,24620],line [939737088,973217796,1006768174,1040244781],line [1073827845,1107308591],line [1141071872,1174564868,1208115246],line [1241571376,1275093041],line [1308684336,1241550898,1275093043],line [1342197791,1375883282,1409421344,637612073,1442979873,1476554765,1510105100,1543675928,1577107479,1610809370,1644298265,1677975579,1711304732,1744859165,1778417694,1811951651,738205738,20524]]

theorem r0 : check bulk .grid .low pal 0 u0 = true := by decide +kernel

theorem a0 : Pocket.Fast.fits s 0 u0 = true := by decide +kernel

theorem b0 : Span .grid .low pal s 0 12 118 :=
  Span.piece r0 a0 (by decide +kernel) (by decide +kernel)

-- 1 rows, 23 cells, 23 distinct entries and 1504 terms before sharing.
def u12 : Pocket.Fast.Batch := [line [1845530625,1879080962,369135647,1912819716,805408786,838942752,1946320937,1979924483,2013421579,2046873610,2080591877,872521761,2113974278,2147500039,2181275661,2214813708,2248192014,2281730063,2315288592,2348847121,906002467,2382385194,2415960107]]

theorem r12 : check bulk .grid .low pal 12 u12 = true := by decide +kernel

theorem a12 : Pocket.Fast.fits s 12 u12 = true := by decide +kernel

theorem b12 : Span .grid .low pal s 12 1 23 :=
  Span.piece r12 a12 (by decide +kernel) (by decide +kernel)

def l13_0 := line [2449518593,2483068930,369131551]

theorem part13_0 : piece 4 .low pal ((pick bulk .grid .low 13).getD []) 0 3 l13_0 = true := by decide +kernel

def l13_3 := line [2516893700,805404690,838938656,1946316841,2550538243,2583949323]

theorem part13_3 : piece 4 .low pal ((pick bulk .grid .low 13).getD []) 3 6 l13_3 = true := by decide +kernel

def l13_9 := line [2617303050,2650857477,872517665,2684370950]

theorem part13_9 : piece 4 .low pal ((pick bulk .grid .low 13).getD []) 9 4 l13_9 = true := by decide +kernel

def l13_13 := line [2717929479,2751893517,2785480716,2818674702,2852163599,2885718032,2919276561,905998371,2382381098,2952826923]

theorem part13_13 : piece 4 .low pal ((pick bulk .grid .low 13).getD []) 13 10 l13_13 = true := by decide +kernel

def u13 : Pocket.Fast.Batch := [((l13_0 ++ l13_3) ++ (l13_9 ++ l13_13))]

theorem r13 : check bulk .grid .low pal 13 u13 = true :=
  from_pieces (piece_join (piece_join part13_0 part13_3 rfl) (piece_join part13_9 part13_13 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem a13 : Pocket.Fast.fits s 13 u13 = true := by decide +kernel

theorem b13 : Span .grid .low pal s 13 1 23 :=
  Span.piece r13 a13 (by decide +kernel) (by decide +kernel)

theorem group0 : Span .grid .low pal s 0 14 164 :=
  (Span.join b0 (Span.join b12 b13 rfl) rfl)

#print axioms group0
end Erdos1020.Stamp.GridLow
