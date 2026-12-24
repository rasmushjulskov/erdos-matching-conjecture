import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 23 entries and 3743 terms before sharing.

def l14_0 := line [2986389505,3019919362,3053494303,3087155204,3120840722,3154165792,268472361]

theorem piece14_0 : piece 4 .middle pal ((pick bulk .grid .middle 14).getD []) 0 7 l14_0 = true := by decide +kernel

def l14_7 := line [3188264963,3221258251,3254804490]

theorem piece14_7 : piece 4 .middle pal ((pick bulk .grid .middle 14).getD []) 7 3 l14_7 = true := by decide +kernel

def l14_10 := line [3288399877,3322171425,3355455494]

theorem piece14_10 : piece 4 .middle pal ((pick bulk .grid .middle 14).getD []) 10 3 l14_10 = true := by decide +kernel

def l14_13 := line [3389038599,3422806029,3456610316,3489681422,3523235855,3556786192,3590365201,3623882787,503345194,3657482283]

theorem piece14_13 : piece 4 .middle pal ((pick bulk .grid .middle 14).getD []) 13 10 l14_13 = true := by decide +kernel

def u14 : Pocket.Fast.Batch := [((l14_0 ++ l14_7) ++ (l14_10 ++ l14_13))]

theorem a14 : Numbered s 14 1 23 u14 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r14 : check bulk .grid .middle pal 14 u14 = true :=
  from_pieces (piece_join (piece_join piece14_0 piece14_7 rfl) (piece_join piece14_10 piece14_13 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b14 : Interval .grid .middle pal s 14 1 23 u14 :=
  Interval.direct r14 a14

-- 64 rows, 128 entries and 130 terms before sharing.

def u15 : Pocket.Fast.Batch := [line [3691429888,3724795950],line [3758198784,3791994883],line [3758194688,36867],line [3758190592,3791953924],line [3758186496,40964],line [3758182400,3791896587],line [3758178304,28683],line [3825528832,3791990796],line [3825524736,24588],line [3825520640,3791970317],line [3825516544,36877],line [3825512448,3791798296],line [3825508352,12312],line [3825504256,3792007193],line [3825500160,16409],line [3825496064,3792068634],line [3825491968,53274],line [32768,3791822893],line [28672,16429],line [24576,3791818798],line [20480,16430],line [3825487872,3791986740],line [3825483776,28724],line [3859419136,3791937589],line [3859415040,24629],line [3859410944,3791888438],line [3859406848,28726],line [3892523008,3791822903],line [3892518912,8247],line [3926437888,3791917112],line [3926433792,24632],line [3825479680,3791962169],line [3825475584,32825],line [3859402752,3791843386],line [3859398656,4154],line [3859394560,3791872059],line [3859390464,20539],line [3892514816,3791921212],line [3892510720,20540],line [3926429696,3791777853],line [3926425600,61],line [3892506624,3791704126],line [3892502528,4158],line [3959836672,3791786047],line [3959832576,8255],line [3825471488,3791761472],line [3825467392,8256],line [3859386368,3791683649],line [3859382272,65],line [3892498432,3791798338],line [3892494336,16450],line [3892490240,3791654979],line [3892486144,67],line [3959828480,3791691844],line [3959824384,4164],line [3993718784,3791777861],line [3993714688,4165],line [16384,3791708230],line [12288,12358],line [3825463296,3791777863],line [3825459200,12359],line [3758174208,3791712328],line [3758170112,4168],line [3892482048,3791720521]]

theorem a15 : Numbered s 15 64 128 u15 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r15 : check bulk .grid .middle pal 15 u15 = true :=
  by decide +kernel

theorem b15 : Interval .grid .middle pal s 15 64 128 u15 :=
  Interval.direct r15 a15

-- 64 rows, 128 entries and 128 terms before sharing.

def u79 : Pocket.Fast.Batch := [line [3892477952,4169],line [3892473856,3791814730],line [3892469760,16458],line [3859378176,3791687755],line [3859374080,75],line [3825455104,3791663180],line [3825451008,76],line [3825446912,3791667277],line [3825442816,77],line [3959820288,3791683662],line [3959816192,78],line [3959812096,3791827023],line [3959808000,8271],line [3926421504,3791675472],line [3926417408,80],line [3926413312,3791806545],line [3926409216,12369],line [3892465664,3791683666],line [3892461568,82],line [4026662912,3791679571],line [4026658816,83],line [4026654720,3791786068],line [4026650624,12372],line [3959803904,3791728725],line [3959799808,85],line [3959795712,3791843414],line [3959791616,8278],line [3926405120,3791667287],line [3926401024,87],line [3993710592,3791663192],line [3993706496,88],line [3993702400,3791736921],line [3993698304,4185],line [3993694208,3791720538],line [3993690112,90],line [3993686016,3791810651],line [3993681920,8283],line [3993677824,3791667292],line [3993673728,4188],line [4026646528,3791720541],line [4026642432,93],line [4060590080,3791659102],line [4060585984,94],line [3959787520,3791724639],line [3959783424,4191],line [3993669632,3791708256],line [3993665536,96],line [3758166016,3791667297],line [3758161920,8289],line [3859369984,3791667298],line [3859365888,8290],line [3926396928,3791667299],line [3926392832,8291],line [8192,3791675492],line [4096,4196],line [3758157824,3791659109],line [3758153728,101],line [3859361792,3791659110],line [3859357696,102],line [3926388736,3791659111],line [3926384640,103],line [3758149632,3791659112],line [3758145536,4200],line [3859353600,3791659113]]

theorem a79 : Numbered s 79 64 128 u79 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r79 : check bulk .grid .middle pal 79 u79 = true :=
  by decide +kernel

theorem b79 : Interval .grid .middle pal s 79 64 128 u79 :=
  Interval.direct r79 a79

def block0002 : Pocket.Fast.Batch :=
  (u14 ++ (u15 ++ u79))

theorem proof0002 : Interval .grid .middle pal s 14 129 279 block0002 := by
  unfold block0002
  with_reducible_and_instances exact (Interval.join b14 (Interval.join b15 b79 rfl) rfl)

#print axioms proof0002
end Erdos1020.Stamp.GridMiddle
