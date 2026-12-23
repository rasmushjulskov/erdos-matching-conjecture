import Erdos1020General.StampGridFarBase

/-! Generated row data for grid-far. -/
namespace Erdos1020.Stamp.GridFar
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 23 entries and 2905 terms before sharing.

def l14_0 := line [2986381313,3019927554,3053494303,3087196164,3120861202,3154235424,268472361,3188277251]

theorem piece14_0 : piece 4 .far pal ((pick bulk .grid .far 14).getD []) 0 8 l14_0 = true := by decide +kernel

def l14_8 := line [3221262347,3254812682,3288432645,3322155041,3355455494]

theorem piece14_8 : piece 4 .far pal ((pick bulk .grid .far 14).getD []) 8 5 l14_8 = true := by decide +kernel

def l14_13 := line [3389046791,3422875661,3456692236,3489697806,3523239951,3556794384,3590373393,3623886883,503345194,3657474091]

theorem piece14_13 : piece 4 .far pal ((pick bulk .grid .far 14).getD []) 13 10 l14_13 = true := by decide +kernel

def u14 : Pocket.Fast.Batch := [(l14_0 ++ (l14_8 ++ l14_13))]

theorem a14 : Numbered s 14 1 23 u14 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r14 : check bulk .grid .far pal 14 u14 = true :=
  from_pieces (piece_join piece14_0 (piece_join piece14_8 piece14_13 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b14 : Interval .grid .far pal s 14 1 23 u14 :=
  Interval.direct r14 a14

-- 64 rows, 128 entries and 130 terms before sharing.

def u15 : Pocket.Fast.Batch := [line [3691462656,3724808238],line [3758268416,3791982595],line [3758264320,36867],line [3758260224,3791978500],line [3758256128,40964],line [3758252032,3791859723],line [3758247936,28683],line [3758243840,3791958028],line [3758239744,24588],line [3758235648,3792035853],line [3758231552,36877],line [3758227456,3791773720],line [3758223360,12312],line [3825643520,3791978521],line [3825639424,16409],line [3825635328,3792093210],line [3825631232,53274],line [32768,3791794221],line [28672,16429],line [24576,3791806510],line [20480,16430],line [3758219264,3791945780],line [3758215168,28724],line [3825627136,3791925301],line [3825623040,24629],line [3825618944,3791933494],line [3825614848,28726],line [3825610752,3791810615],line [3825606656,8247],line [3859443712,3791896632],line [3859439616,24632],line [3758211072,3791892537],line [3758206976,32825],line [3825602560,3791814714],line [3825598464,4154],line [3825594368,3791822907],line [3825590272,20539],line [3825586176,3791888444],line [3825582080,20540],line [3859435520,3791781949],line [3859431424,61],line [3825577984,3791700030],line [3825573888,4158],line [3859427328,3791843391],line [3859423232,8255],line [3758202880,3791724608],line [3758198784,8256],line [3825569792,3791695937],line [3825565696,65],line [3825561600,3791786050],line [3825557504,16450],line [3825553408,3791663171],line [3825549312,67],line [3859419136,3791695940],line [3859415040,4164],line [3892559872,3791761477],line [3892555776,4165],line [16384,3791700038],line [12288,12358],line [3825545216,3791740999],line [3825541120,12359],line [3758194688,3791675464],line [3758190592,4168],line [3758186496,3791700041]]

theorem a15 : Numbered s 15 64 128 u15 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r15 : check bulk .grid .far pal 15 u15 = true :=
  by decide +kernel

theorem b15 : Interval .grid .far pal s 15 64 128 u15 :=
  Interval.direct r15 a15

-- 64 rows, 128 entries and 128 terms before sharing.

def u79 : Pocket.Fast.Batch := [line [3758182400,4169],line [3758178304,3791814730],line [3758174208,16458],line [3825537024,3791687755],line [3825532928,75],line [3758170112,3791663180],line [3758166016,76],line [3825528832,3791667277],line [3825524736,77],line [3859410944,3791683662],line [3859406848,78],line [3859402752,3791757391],line [3859398656,8271],line [3825520640,3791671376],line [3825516544,80],line [3825512448,3791814737],line [3825508352,12369],line [3825504256,3791679570],line [3825500160,82],line [3859394560,3791675475],line [3859390464,83],line [3859386368,3791794260],line [3859382272,12372],line [3926405120,3791732821],line [3926401024,85],line [3926396928,3791810646],line [3926392832,8278],line [3859378176,3791667287],line [3859374080,87],line [3892551680,3791663192],line [3892547584,88],line [3892543488,3791736921],line [3892539392,4185],line [3959885824,3791720538],line [3959881728,90],line [3959877632,3791802459],line [3959873536,8283],line [3892535296,3791667292],line [3892531200,4188],line [3859369984,3791708253],line [3859365888,93],line [3892527104,3791663198],line [3892523008,94],line [3825496064,3791708255],line [3825491968,4191],line [3892518912,3791720544],line [3892514816,96],line [3758161920,3791671393],line [3758157824,8289],line [3825487872,3791671394],line [3825483776,8290],line [3859361792,3791671395],line [3859357696,8291],line [8192,3791663204],line [4096,4196],line [3758153728,3791663205],line [3758149632,101],line [3825479680,3791663206],line [3825475584,102],line [3859353600,3791663207],line [3859349504,103],line [3758145536,3791659112],line [3758141440,4200],line [3825471488,3791659113]]

theorem a79 : Numbered s 79 64 128 u79 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r79 : check bulk .grid .far pal 79 u79 = true :=
  by decide +kernel

theorem b79 : Interval .grid .far pal s 79 64 128 u79 :=
  Interval.direct r79 a79

-- 3 rows, 6 entries and 6 terms before sharing.

def u143 : Pocket.Fast.Batch := [line [3825467392,4201],line [3859345408,3791659114],line [3859341312,4202]]

theorem a143 : Numbered s 143 3 6 u143 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r143 : check bulk .grid .far pal 143 u143 = true :=
  by decide +kernel

theorem b143 : Interval .grid .far pal s 143 3 6 u143 :=
  Interval.direct r143 a143

def block0001 : Pocket.Fast.Batch :=
  ((u14 ++ u15) ++ (u79 ++ u143))

theorem proof0001 : Interval .grid .far pal s 14 132 285 block0001 := by
  unfold block0001
  with_reducible_and_instances exact (Interval.join (Interval.join b14 b15 rfl) (Interval.join b79 b143 rfl) rfl)

#print axioms proof0001
end Erdos1020.Stamp.GridFar
