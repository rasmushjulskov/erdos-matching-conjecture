import Erdos1020General.StampGridBase
import Erdos1020General.StampSplit

/-! Generated literals for the low region and the grid area. -/
namespace Erdos1020.Stamp.GridLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

-- 13 rows, 99 cells, 66 distinct entries and 1975 terms before sharing.
def u1246 : Pocket.Fast.Batch := [line [20602867764,20636364857,20669980725,20703404073,20736901157,20770234531,20804038689,20837924890,20871393305,20904816694,20938195059,20971733110,21005127806,21038866559,21072220292,21105942661,21139349666,21172998329,21206458610,3758096911],line [23186276404,23219822649,23253401653,23286919209,23320449061,23353966755,23286923297,19461857306,19495321625,19528745014,23387730035,19629400182,23421067390,19562258559,23454613636,23488376965,19696517282,3758096954],line [19730321460,19763781650,19193352205,19226894348,19260493850,19294142491,19327438882,19360940157,3758096852],line [19730337845,19763752993,19193376794,19226849305,19260698678,19327373427,19360923774,19294167167,3758096955],line [19797479428,19831091203,8205,3758096573],line [23521865780,23555412025,23588974645,23622500393,19193372698,19226845209,19260694582,19294163071,19360936068,19327357061,3758096956],line [19797532685,19831119884,20506,3758096583],line [19797655578,19831144473,12342,3758096957],line [8300],line [19864395776,19897864238,19864399917,4865482800,5066817643],line [6543138821,3758096390],line [19931717636,19965329411,19998535694,20032081939,3758096610],line [20065804306,20099547149,20133134348,20166340635,20199960610,20233408550,3758096853]]

theorem r1246 : check bulk .grid .low pal 1246 u1246 = true := by decide +kernel

theorem a1246 : Pocket.Fast.fits s 1246 u1246 = true := by decide +kernel

theorem b1246 : Span .grid .low pal s 1246 13 99 :=
  Span.piece r1246 a1246 (by decide +kernel) (by decide +kernel)

-- 72 rows, 125 cells, 37 distinct entries and 1040 terms before sharing.
def u1259 : Pocket.Fast.Batch := [line [21240475700,21273960505,21307461673,21340938277,21374529569,21408440346,21441908761,21474848883,21508415606,21541949567,21575524485,21609115833,3758096912],line [23656091700,23689637945,23723184169,23756685349,23723143201,20099661850,20133150745,23790125171,20233457782,20166340735,23823683717,3758096958],line [20267139090,19931766797,19965353996,19998556187,20032176162,3758096854],line [20267110433,19931885594,19965374489,20032135283,19998560383,3758096959],line [6576922628,6610485251,6543138830,3758096399],line [23857442868,23890980921,23924531241,19931881498,19965370393,19998556287,20032106629,3758096960],line [6576939021,6610477068,6543138843,3758096412],line [6576959514,6610423833,6543130751,3758096961],line [8303],line [8306],line [15368069120,3724718126],line [12293],line [24595],line [20499],line [16422],line [49337],line [12326],line [45241],line [28916],line [28919],line [12322],line [20598],line [37110],line [37118],line [28933],line [12302],line [8226],line [16502],line [33014],line [20736],line [16517],line [4123],line [8307],line [8311],line [20732],line [20739],line [4231],line [12433],line [32816],line [16386],line [20489],line [16406],line [16420],line [16401],line [12318],line [4145],line [4203],line [16561],line [16565],line [12866],line [12867],line [16602],line [12868],line [4205],line [4208],line [15367979054,3724767277],line [16560],line [24756],line [20747],line [20748],line [12478],line [12488],line [24845],line [8462],line [15368073261,3724566598],line [15368212484,3725058051],line [12306],line [12325],line [20725],line [8447],line [8233],line [4234]]

theorem r1259 : check bulk .grid .low pal 1259 u1259 = true := by decide +kernel

theorem a1259 : Pocket.Fast.fits s 1259 u1259 = true := by decide +kernel

theorem b1259 : Span .grid .low pal s 1259 72 125 :=
  Span.piece r1259 a1259 (by decide +kernel) (by decide +kernel)

-- 72 rows, 74 cells, 3 distinct entries and 78 terms before sharing.
def u1331 : Pocket.Fast.Batch := [line [24586],line [8464],line [15368241155,3724836875],line [15368183860,3724947513],line [12464],line [20660],line [16651],line [20753],line [20756],line [16652],line [8467],line [8773],line [4678],line [8472],line [8224],line [16665],line [8210],line [8229],line [16629],line [20733],line [20740],line [4351],line [4360],line [8223],line [4679],line [4128],line [8463],line [16577],line [16669],line [8382],line [12556],line [16660],line [12577],line [4393],line [8469],line [4391],line [8776],line [4681],line [4378],line [8389],line [4396],line [12584],line [4400],line [4137],line [255],line [16644],line [12595],line [4413],line [4358],line [4411],line [8778],line [4683],line [4293],line [8478],line [8488],line [4412],line [4418],line [4421],line [16564],line [12555],line [16657],line [12616],line [8481],line [12564],line [4389],line [8780],line [4685],line [12569],line [12481],line [4427],line [12582],line [4428]]

theorem r1331 : check bulk .grid .low pal 1331 u1331 = true := by decide +kernel

theorem a1331 : Pocket.Fast.fits s 1331 u1331 = true := by decide +kernel

theorem b1331 : Span .grid .low pal s 1331 72 74 :=
  Span.piece r1331 a1331 (by decide +kernel) (by decide +kernel)

-- 72 rows, 79 cells, 3 distinct entries and 93 terms before sharing.
def u1403 : Pocket.Fast.Batch := [line [12624],line [4436],line [4133],line [12533],line [16637],line [12629],line [8499],line [12548],line [4408],line [8782],line [4687],line [8385],line [12573],line [8486],line [4409],line [8528],line [4440],line [4444],line [4445],line [41145],line [24820],line [24823],line [12638],line [20840],line [33022],line [20839],line [16976],line [12881],line [12561],line [12541],line [8520],line [8533],line [4469],line [4482],line [4495],line [4496],line [12689],line [15368232973,3725094924],line [8225],line [4216],line [4347],line [4354],line [8329],line [147],line [12311],line [8606],line [15368232972,3724718104],line [15368151093,3724857403],line [202],line [284],line [210],line [4410],line [205],line [4407],line [4454],line [15367966775,3724599358],line [15368249370,3725090841],line [4261],line [4302],line [4452],line [363],line [4307],line [4312],line [12705],line [8610],line [15368155161,3724681287],line [15367983164,3724775490],line [291],line [309],line [4477],line [4490],line [4473]]

theorem r1403 : check bulk .grid .low pal 1403 u1403 = true := by decide +kernel

theorem a1403 : Pocket.Fast.fits s 1403 u1403 = true := by decide +kernel

theorem b1403 : Span .grid .low pal s 1403 72 79 :=
  Span.piece r1403 a1403 (by decide +kernel) (by decide +kernel)

-- 72 rows, 75 cells, 3 distinct entries and 81 terms before sharing.
def u1475 : Pocket.Fast.Batch := [line [4486],line [4505],line [15367995455,3724595268],line [15367966789,3724570716],line [15368065024,3724714030],line [8197],line [16403],line [12307],line [8230],line [37049],line [4134],line [32953],line [20724],line [20727],line [28857],line [16628],line [16631],line [8542],line [8593],line [12406],line [28918],line [28926],line [16744],line [4509],line [12718],line [4130],line [8310],line [24822],line [24830],line [12648],line [12655],line [24837],line [4211],line [4215],line [16636],line [16743],line [4508],line [4525],line [12654],line [4539],line [8206],line [34],line [4214],line [20726],line [20734],line [20741],line [16640],line [16643],line [12421],line [8325],line [12544],line [16645],line [8559],line [8622],line [4531],line [4534],line [4530],line [4359],line [4544],line [27],line [115],line [119],line [12540],line [12647],line [8558],line [12547],line [4466],line [135],line [4533],line [8337],line [127],line [166]]

theorem r1475 : check bulk .grid .low pal 1475 u1475 = true := by decide +kernel

theorem a1475 : Pocket.Fast.fits s 1475 u1475 = true := by decide +kernel

theorem b1475 : Span .grid .low pal s 1475 72 75 :=
  Span.piece r1475 a1475 (by decide +kernel) (by decide +kernel)

theorem group8 : Span .grid .low pal s 1246 301 452 :=
  (Span.join (Span.join b1246 b1259 rfl) (Span.join b1331 (Span.join b1403 b1475 rfl) rfl) rfl)

#print axioms group8
end Erdos1020.Stamp.GridLow
