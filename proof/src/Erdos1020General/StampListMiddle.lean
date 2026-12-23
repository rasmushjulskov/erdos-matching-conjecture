import Erdos1020General.StampListBase

/-! Explicit parameter lists generated from the archived headers. -/
namespace Erdos1020.Stamp.Pieces.Middle
open Erdos1020.Domains Slice.Traces.Moments Dyad
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

def tailFour0 : List Spot :=
  [.fixed 2 24, .vertical 2 ⟨197,4992,203,4992⟩, .fixed 2 26, .vertical 2 ⟨55,1536,19,512⟩,
   .fixed 2 28, .fixed 2 29, .vertical 2 ⟨59,1792,61,1792⟩, .fixed 2 31,
   .fixed 2 32, .fixed 2 33, .fixed 2 34, .vertical 2 ⟨93,3344,289,10032⟩,
   .fixed 2 36, .vertical 2 ⟨293,10944,299,10944⟩, .fixed 2 38, .vertical 2 ⟨211,8448,221,8448⟩]

def tailFour16 : List Spot :=
  [.fixed 2 41, .vertical 2 ⟨83,3526,85,3526⟩, .fixed 2 43, .vertical 2 ⟨349,15744,121,5248⟩,
   .fixed 2 46, .vertical 2 ⟨371,17664,127,5888⟩, .fixed 2 48, .vertical 2 ⟨1,58,1,49⟩,
   .vertical 2 ⟨253,17052,97,5684⟩, .vertical 2 ⟨1,72,1,68⟩, .vertical 2 ⟨1183,94656,1297,94656⟩, .fixed 2 81,
   .fixed 2 82, .vertical 2 ⟨55,4698,19,1566⟩, .fixed 2 86, .fixed 2 87]

def tailFour32 : List Spot :=
  [.vertical 2 ⟨1,112,9,784⟩, .vertical 2 ⟨1,119,1,113⟩, .vertical 2 ⟨981,171760,1443,171760⟩, .vertical 2 ⟨1,190,1,176⟩,
   .vertical 2 ⟨13,3616,19,3616⟩, .vertical 2 ⟨1,287,1,279⟩, .vertical 2 ⟨83,29574,719,207018⟩, .vertical 2 ⟨1,371,1,357⟩,
   .vertical 2 ⟨1,1116,1,372⟩, .vertical 2 ⟨0,1,1,1117⟩, .fixed 3 24, .vertical 3 ⟨33,832,101,2496⟩,
   .fixed 3 26, .vertical 3 ⟨109,3072,115,3072⟩, .fixed 3 29, .fixed 3 30]

def tailFour48 : List Spot :=
  [.fixed 3 31, .fixed 3 32, .fixed 3 33, .fixed 3 34,
   .vertical 3 ⟨93,3344,289,10032⟩, .fixed 3 36, .vertical 3 ⟨31,1152,595,21888⟩, .fixed 3 38,
   .vertical 3 ⟨211,8448,221,8448⟩, .fixed 3 41, .fixed 3 42, .vertical 3 ⟨57,2624,185,7872⟩,
   .fixed 3 47, .fixed 3 48, .fixed 3 49, .vertical 3 ⟨50,2597,52,2597⟩]

def tailFour64 : List Spot :=
  [.fixed 3 52, .fixed 3 53, .vertical 3 ⟨431,24304,457,24304⟩, .fixed 3 57,
   .fixed 3 58, .vertical 3 ⟨233,14136,81,4712⟩, .fixed 3 61, .fixed 3 62,
   .vertical 3 ⟨23,1568,25,1568⟩, .fixed 3 69, .vertical 3 ⟨31,2208,95,6624⟩, .fixed 3 72,
   .vertical 3 ⟨193,14352,199,14352⟩, .fixed 3 75, .vertical 3 ⟨67,5200,69,5200⟩, .fixed 3 78]

def tailFour80 : List Spot :=
  [.vertical 3 ⟨2585,216384,2759,216384⟩, .fixed 3 84, .fixed 3 85, .vertical 3 ⟨57,4928,173,14784⟩,
   .fixed 3 87, .fixed 3 88, .vertical 3 ⟨17,1568,53,4704⟩, .fixed 3 93,
   .fixed 3 94, .vertical 3 ⟨377,36456,129,12152⟩, .fixed 3 97, .fixed 3 98,
   .vertical 3 ⟨1,102,1,99⟩, .vertical 3 ⟨1649,177408,157,16128⟩, .fixed 3 108, .vertical 3 ⟨433,48384,149,16128⟩]

def tailFour96 : List Spot :=
  [.fixed 3 112, .vertical 3 ⟨1879,250272,203,22752⟩, .fixed 3 134, .vertical 3 ⟨1077,149008,1107,149008⟩,
   .fixed 3 139, .vertical 3 ⟨35,5293,38,5293⟩, .vertical 3 ⟨1,158,1,152⟩, .vertical 3 ⟨1,264,5,792⟩,
   .vertical 3 ⟨1,267,1,265⟩, .vertical 3 ⟨153,43460,1137,304220⟩, .vertical 3 ⟨1,287,1,285⟩, .vertical 3 ⟨59,20405,71,20405⟩,
   .vertical 3 ⟨1,385,1,346⟩, .vertical 3 ⟨1,848,11,4240⟩, .vertical 3 ⟨1,1234,1,849⟩, .vertical 3 ⟨5,13584,11,13584⟩]

def tailFour112 : List Spot :=
  [.vertical 3 ⟨0,1,1,2717⟩]

def tailFour : List Spot :=
  (((tailFour0 ++ tailFour16) ++ (tailFour32 ++ tailFour48)) ++ ((tailFour64 ++ tailFour80) ++ (tailFour96 ++ tailFour112)))

def x0 : List Spot :=
  [.horizontal 3 ⟨1,32,1,24⟩, .fixed 33 3, .horizontal 3 ⟨181,8448,251,8448⟩, .fixed 47 3,
   .fixed 48 3, .horizontal 3 ⟨1,61,1,49⟩, .horizontal 3 ⟨45,3136,51,3136⟩, .horizontal 3 ⟨1,98,1,70⟩,
   .horizontal 3 ⟨1,198,1,99⟩, .horizontal 3 ⟨0,1,1,199⟩, .horizontal 4 ⟨1,32,1,24⟩, .horizontal 4 ⟨1,35,1,33⟩,
   .horizontal 4 ⟨191,8448,241,8448⟩, .horizontal 4 ⟨1,48,1,45⟩, .horizontal 4 ⟨1,62,1,49⟩, .horizontal 4 ⟨23,1568,25,1568⟩]

def x16 : List Spot :=
  [.horizontal 4 ⟨1,98,1,69⟩, .horizontal 4 ⟨1,158,1,99⟩, .horizontal 4 ⟨1,264,5,792⟩, .horizontal 4 ⟨1,282,1,265⟩,
   .horizontal 4 ⟨1,4240,3,848⟩, .horizontal 4 ⟨0,1,1,4241⟩, .horizontal 5 ⟨1,32,1,24⟩, .fixed 33 5,
   .fixed 34 5, .horizontal 5 ⟨31,1408,41,1408⟩, .horizontal 5 ⟨1,48,1,46⟩, .horizontal 5 ⟨1,61,1,49⟩,
   .horizontal 5 ⟨45,3136,51,3136⟩, .horizontal 5 ⟨1,98,1,70⟩, .horizontal 5 ⟨1,121,1,99⟩, .horizontal 5 ⟨1,528,13,1584⟩]

def x32 : List Spot :=
  [.horizontal 5 ⟨1,604,1,529⟩, .horizontal 5 ⟨1,4232,7,4232⟩, .horizontal 5 ⟨0,1,1,4233⟩, .horizontal 6 ⟨1,32,1,24⟩,
   .fixed 33 6, .horizontal 6 ⟨181,8448,251,8448⟩, .fixed 47 6, .fixed 48 6,
   .horizontal 6 ⟨1,60,1,49⟩, .horizontal 6 ⟨11,784,13,784⟩, .horizontal 6 ⟨1,98,1,72⟩, .horizontal 6 ⟨1,113,1,99⟩,
   .horizontal 6 ⟨1,792,7,792⟩, .horizontal 6 ⟨1,906,1,793⟩, .horizontal 6 ⟨1,6344,7,6344⟩, .horizontal 6 ⟨1,6549,1,6345⟩]

def x48 : List Spot :=
  [.horizontal 6 ⟨17,203040,31,203040⟩, .horizontal 6 ⟨1,11988,1,11944⟩, .horizontal 6 ⟨6395,80836992,101147,1212554880⟩, .horizontal 6 ⟨1,12690,1,12641⟩,
   .horizontal 6 ⟨0,1,1,12691⟩, .horizontal 7 ⟨1,32,1,24⟩, .horizontal 7 ⟨1,48,1,33⟩, .horizontal 7 ⟨1,60,1,49⟩,
   .horizontal 7 ⟨11,784,13,784⟩, .horizontal 7 ⟨1,98,1,72⟩, .horizontal 7 ⟨1,121,1,99⟩, .horizontal 7 ⟨1,528,13,1584⟩,
   .horizontal 7 ⟨1,651,1,529⟩, .horizontal 7 ⟨3,8464,13,8464⟩, .horizontal 7 ⟨0,1,1,2822⟩, .horizontal 8 ⟨1,32,1,24⟩]

def x64 : List Spot :=
  [.horizontal 8 ⟨1,48,1,33⟩, .horizontal 8 ⟨1,60,1,49⟩, .horizontal 8 ⟨11,784,13,784⟩, .horizontal 8 ⟨1,98,1,72⟩,
   .horizontal 8 ⟨1,121,1,99⟩, .horizontal 8 ⟨1,528,13,1584⟩, .horizontal 8 ⟨1,651,1,529⟩, .horizontal 8 ⟨3,8464,13,8464⟩,
   .horizontal 8 ⟨0,1,1,2822⟩, .horizontal 9 ⟨1,32,1,24⟩, .horizontal 9 ⟨1,48,1,33⟩, .horizontal 9 ⟨1,60,1,49⟩,
   .horizontal 9 ⟨11,784,13,784⟩, .horizontal 9 ⟨1,98,1,72⟩, .horizontal 9 ⟨1,121,1,99⟩, .horizontal 9 ⟨1,528,13,1584⟩]

def x80 : List Spot :=
  [.horizontal 9 ⟨1,651,1,529⟩, .horizontal 9 ⟨3,8464,13,8464⟩, .horizontal 9 ⟨0,1,1,2822⟩, .horizontal 10 ⟨1,32,1,24⟩,
   .horizontal 10 ⟨1,48,1,33⟩, .horizontal 10 ⟨1,60,1,49⟩, .horizontal 10 ⟨11,784,13,784⟩, .horizontal 10 ⟨1,98,1,72⟩,
   .horizontal 10 ⟨1,121,1,99⟩, .horizontal 10 ⟨1,528,13,1584⟩, .horizontal 10 ⟨1,651,1,529⟩, .horizontal 10 ⟨3,8464,13,8464⟩,
   .horizontal 10 ⟨0,1,1,2822⟩, .horizontal 11 ⟨1,32,1,24⟩, .horizontal 11 ⟨1,48,1,33⟩, .horizontal 11 ⟨1,60,1,49⟩]

def x96 : List Spot :=
  [.horizontal 11 ⟨11,784,13,784⟩, .horizontal 11 ⟨1,98,1,72⟩, .horizontal 11 ⟨1,121,1,99⟩, .horizontal 11 ⟨1,528,13,1584⟩,
   .horizontal 11 ⟨1,651,1,529⟩, .horizontal 11 ⟨3,8464,13,8464⟩, .horizontal 11 ⟨0,1,1,2822⟩, .horizontal 12 ⟨1,32,1,24⟩,
   .horizontal 12 ⟨1,48,1,33⟩, .horizontal 12 ⟨1,60,1,49⟩, .horizontal 12 ⟨11,784,13,784⟩, .horizontal 12 ⟨1,98,1,72⟩,
   .horizontal 12 ⟨1,121,1,99⟩, .horizontal 12 ⟨1,528,13,1584⟩, .horizontal 12 ⟨1,651,1,529⟩, .horizontal 12 ⟨3,8464,13,8464⟩]

def x112 : List Spot :=
  [.horizontal 12 ⟨0,1,1,2822⟩, .horizontal 13 ⟨1,32,1,24⟩, .horizontal 13 ⟨1,48,1,33⟩, .horizontal 13 ⟨1,60,1,49⟩,
   .horizontal 13 ⟨11,784,13,784⟩, .horizontal 13 ⟨1,98,1,72⟩, .horizontal 13 ⟨1,113,1,99⟩, .horizontal 13 ⟨1,792,7,792⟩,
   .horizontal 13 ⟨1,975,1,793⟩, .horizontal 13 ⟨3,12688,1,976⟩, .horizontal 13 ⟨0,1,1,4230⟩, .horizontal 14 ⟨1,32,1,24⟩,
   .horizontal 14 ⟨1,48,1,33⟩, .horizontal 14 ⟨1,60,1,49⟩, .horizontal 14 ⟨11,784,13,784⟩, .horizontal 14 ⟨1,98,1,72⟩]

def x128 : List Spot :=
  [.horizontal 14 ⟨1,113,1,99⟩, .horizontal 14 ⟨1,792,7,792⟩, .horizontal 14 ⟨1,906,1,793⟩, .horizontal 14 ⟨1,6344,7,6344⟩,
   .horizontal 14 ⟨0,1,1,6345⟩, .horizontal 15 ⟨1,32,1,24⟩, .horizontal 15 ⟨1,48,1,33⟩, .horizontal 15 ⟨1,60,1,49⟩,
   .horizontal 15 ⟨11,784,13,784⟩, .horizontal 15 ⟨1,98,1,72⟩, .horizontal 15 ⟨1,113,1,99⟩, .horizontal 15 ⟨1,792,7,792⟩,
   .horizontal 15 ⟨1,906,1,793⟩, .horizontal 15 ⟨1,6344,7,6344⟩, .horizontal 15 ⟨1,10151,1,6345⟩, .horizontal 15 ⟨1,16920,1,10152⟩]

def x144 : List Spot :=
  [.horizontal 15 ⟨0,1,1,16921⟩, .horizontal 16 ⟨1,32,1,24⟩, .horizontal 16 ⟨1,48,1,33⟩, .horizontal 16 ⟨1,60,1,49⟩,
   .horizontal 16 ⟨11,784,13,784⟩, .horizontal 16 ⟨1,98,1,72⟩, .horizontal 16 ⟨1,113,1,99⟩, .horizontal 16 ⟨1,792,7,792⟩,
   .horizontal 16 ⟨1,906,1,793⟩, .horizontal 16 ⟨1,6344,7,6344⟩, .horizontal 16 ⟨1,8459,1,6345⟩, .horizontal 16 ⟨1,25380,1,8460⟩,
   .horizontal 16 ⟨0,1,1,25381⟩, .horizontal 17 ⟨1,32,1,24⟩, .horizontal 17 ⟨1,48,1,33⟩, .horizontal 17 ⟨1,60,1,49⟩]

def x160 : List Spot :=
  [.horizontal 17 ⟨11,784,13,784⟩, .horizontal 17 ⟨1,98,1,72⟩, .horizontal 17 ⟨1,113,1,99⟩, .horizontal 17 ⟨1,792,7,792⟩,
   .horizontal 17 ⟨1,906,1,793⟩, .horizontal 17 ⟨1,6344,7,6344⟩, .horizontal 17 ⟨1,7251,1,6345⟩, .horizontal 17 ⟨1,50760,7,50760⟩,
   .horizontal 17 ⟨0,1,1,50761⟩, .horizontal 18 ⟨1,32,1,24⟩, .horizontal 18 ⟨1,48,1,33⟩, .horizontal 18 ⟨1,60,1,49⟩,
   .horizontal 18 ⟨11,784,13,784⟩, .horizontal 18 ⟨1,98,1,72⟩, .horizontal 18 ⟨1,113,1,99⟩, .horizontal 18 ⟨1,792,7,792⟩]

def x176 : List Spot :=
  [.horizontal 18 ⟨1,906,1,793⟩, .horizontal 18 ⟨1,6344,7,6344⟩, .horizontal 18 ⟨1,7251,1,6345⟩, .horizontal 18 ⟨1,50760,7,50760⟩,
   .horizontal 18 ⟨1,62475,1,50761⟩, .horizontal 18 ⟨3,812176,13,812176⟩, .horizontal 18 ⟨1,333201,1,270726⟩, .horizontal 18 ⟨1,1443872,13,4331616⟩,
   .horizontal 18 ⟨0,1,1,1443873⟩, .horizontal 19 ⟨1,32,1,24⟩, .horizontal 19 ⟨1,48,1,33⟩, .horizontal 19 ⟨1,60,1,49⟩,
   .horizontal 19 ⟨11,784,13,784⟩, .horizontal 19 ⟨1,98,1,72⟩, .horizontal 19 ⟨1,113,1,99⟩, .horizontal 19 ⟨1,792,7,792⟩]

def x192 : List Spot :=
  [.horizontal 19 ⟨1,906,1,793⟩, .horizontal 19 ⟨1,6344,7,6344⟩, .horizontal 19 ⟨1,6767,1,6345⟩, .horizontal 19 ⟨1,101520,1,6768⟩,
   .horizontal 19 ⟨0,1,1,101521⟩, .horizontal 20 ⟨1,32,1,24⟩, .horizontal 20 ⟨1,48,1,33⟩, .horizontal 20 ⟨1,60,1,49⟩,
   .horizontal 20 ⟨11,784,13,784⟩, .horizontal 20 ⟨1,98,1,72⟩, .horizontal 20 ⟨1,113,1,99⟩, .horizontal 20 ⟨1,792,7,792⟩,
   .horizontal 20 ⟨1,906,1,793⟩, .horizontal 20 ⟨1,6344,7,6344⟩, .horizontal 20 ⟨1,6767,1,6345⟩, .horizontal 20 ⟨1,101520,1,6768⟩]

def x208 : List Spot :=
  [.horizontal 20 ⟨0,1,1,101521⟩, .horizontal 21 ⟨1,32,1,24⟩, .horizontal 21 ⟨1,48,1,33⟩, .horizontal 21 ⟨1,60,1,49⟩,
   .horizontal 21 ⟨11,784,13,784⟩, .horizontal 21 ⟨1,98,1,72⟩, .horizontal 21 ⟨1,113,1,99⟩, .horizontal 21 ⟨1,792,7,792⟩,
   .horizontal 21 ⟨1,845,1,793⟩, .horizontal 21 ⟨1,12688,15,12688⟩, .horizontal 21 ⟨0,1,1,12689⟩, .horizontal 22 ⟨1,32,1,24⟩,
   .horizontal 22 ⟨1,48,1,33⟩, .horizontal 22 ⟨1,60,1,49⟩, .horizontal 22 ⟨11,784,13,784⟩, .horizontal 22 ⟨1,98,1,72⟩]

def x224 : List Spot :=
  [.horizontal 22 ⟨1,113,1,99⟩, .horizontal 22 ⟨1,792,7,792⟩, .horizontal 22 ⟨1,845,1,793⟩, .horizontal 22 ⟨1,12688,15,12688⟩,
   .horizontal 22 ⟨0,1,1,12689⟩, .horizontal 23 ⟨1,32,1,24⟩, .horizontal 23 ⟨1,48,1,33⟩, .horizontal 23 ⟨1,60,1,49⟩,
   .horizontal 23 ⟨11,784,13,784⟩, .horizontal 23 ⟨1,98,1,72⟩, .horizontal 23 ⟨1,113,1,99⟩, .horizontal 23 ⟨1,792,7,792⟩,
   .horizontal 23 ⟨1,845,1,793⟩, .horizontal 23 ⟨1,12688,15,12688⟩, .horizontal 23 ⟨0,1,1,12689⟩]

def x : List Spot :=
  (((x0 ++ (x16 ++ x32)) ++ ((x48 ++ x64) ++ (x80 ++ x96))) ++ (((x112 ++ x128) ++ (x144 ++ x160)) ++ ((x176 ++ x192) ++ (x208 ++ x224))))

def y0 : List Spot :=
  [.vertical 4 ⟨1,48,1,24⟩, .vertical 4 ⟨1,65,1,49⟩, .vertical 4 ⟨1,196,3,196⟩, .vertical 4 ⟨0,1,1,197⟩,
   .vertical 5 ⟨1,48,1,24⟩, .vertical 5 ⟨1,65,1,49⟩, .vertical 5 ⟨1,196,3,196⟩, .vertical 5 ⟨0,1,1,197⟩,
   .vertical 6 ⟨1,48,1,24⟩, .vertical 6 ⟨1,65,1,49⟩, .vertical 6 ⟨1,196,3,196⟩, .vertical 6 ⟨0,1,1,197⟩,
   .vertical 7 ⟨1,48,1,24⟩, .vertical 7 ⟨1,65,1,49⟩, .vertical 7 ⟨1,196,3,196⟩, .vertical 7 ⟨0,1,1,197⟩]

def y16 : List Spot :=
  [.vertical 8 ⟨1,48,1,24⟩, .vertical 8 ⟨1,65,1,49⟩, .vertical 8 ⟨1,196,3,196⟩, .vertical 8 ⟨1,225,1,197⟩,
   .vertical 8 ⟨1,1576,7,1576⟩, .vertical 8 ⟨0,1,1,1577⟩, .vertical 9 ⟨1,48,1,24⟩, .vertical 9 ⟨1,60,1,49⟩,
   .vertical 9 ⟨3,784,13,784⟩, .vertical 9 ⟨1,279,1,262⟩, .vertical 9 ⟨1,4192,15,4192⟩, .vertical 9 ⟨0,1,1,4193⟩,
   .vertical 10 ⟨1,48,1,24⟩, .vertical 10 ⟨1,60,1,49⟩, .vertical 10 ⟨3,784,13,784⟩, .vertical 10 ⟨1,279,1,262⟩]

def y32 : List Spot :=
  [.vertical 10 ⟨1,4192,15,4192⟩, .vertical 10 ⟨0,1,1,4193⟩, .vertical 11 ⟨1,48,1,24⟩, .vertical 11 ⟨1,60,1,49⟩,
   .vertical 11 ⟨3,784,13,784⟩, .vertical 11 ⟨1,299,1,262⟩, .vertical 11 ⟨1,2096,7,2096⟩, .vertical 11 ⟨0,1,1,2097⟩,
   .vertical 12 ⟨1,48,1,24⟩, .vertical 12 ⟨1,60,1,49⟩, .vertical 12 ⟨3,784,13,784⟩, .vertical 12 ⟨1,299,1,262⟩,
   .vertical 12 ⟨1,2096,7,2096⟩, .vertical 12 ⟨1,2113,1,2097⟩, .vertical 12 ⟨16915,37511136,17749,37511136⟩, .vertical 12 ⟨1,2236,1,2218⟩]

def y48 : List Spot :=
  [.vertical 12 ⟨1,33552,5,11184⟩, .vertical 12 ⟨0,1,1,33553⟩, .vertical 13 ⟨1,48,1,24⟩, .vertical 13 ⟨1,60,1,49⟩,
   .vertical 13 ⟨3,784,13,784⟩, .vertical 13 ⟨1,299,1,262⟩, .vertical 13 ⟨1,2096,7,2096⟩, .vertical 13 ⟨0,1,1,2097⟩,
   .vertical 14 ⟨1,48,1,24⟩, .vertical 14 ⟨1,60,1,49⟩, .vertical 14 ⟨3,784,13,784⟩, .vertical 14 ⟨1,299,1,262⟩,
   .vertical 14 ⟨1,2096,7,2096⟩, .vertical 14 ⟨0,1,1,2097⟩, .vertical 15 ⟨1,48,1,24⟩, .vertical 15 ⟨1,55,1,49⟩]

def y64 : List Spot :=
  [.vertical 15 ⟨1,392,1,56⟩, .vertical 15 ⟨0,1,1,393⟩, .vertical 16 ⟨1,48,1,24⟩, .vertical 16 ⟨1,55,1,49⟩,
   .vertical 16 ⟨1,392,1,56⟩, .vertical 16 ⟨0,1,1,393⟩, .vertical 17 ⟨1,48,1,24⟩, .vertical 17 ⟨1,55,1,49⟩,
   .vertical 17 ⟨1,392,1,56⟩, .vertical 17 ⟨0,1,1,393⟩, .vertical 18 ⟨1,48,1,24⟩, .vertical 18 ⟨1,55,1,49⟩,
   .vertical 18 ⟨1,392,1,56⟩, .vertical 18 ⟨0,1,1,393⟩, .vertical 19 ⟨1,48,1,24⟩, .vertical 19 ⟨1,55,1,49⟩]

def y80 : List Spot :=
  [.vertical 19 ⟨1,392,1,56⟩, .vertical 19 ⟨0,1,1,393⟩, .vertical 20 ⟨1,48,1,24⟩, .vertical 20 ⟨1,55,1,49⟩,
   .vertical 20 ⟨1,392,1,56⟩, .vertical 20 ⟨0,1,1,393⟩, .vertical 21 ⟨1,48,1,24⟩, .vertical 21 ⟨1,52,1,49⟩,
   .vertical 21 ⟨1,784,15,784⟩, .vertical 21 ⟨0,1,1,785⟩, .vertical 22 ⟨1,48,1,24⟩, .vertical 22 ⟨1,52,1,49⟩,
   .vertical 22 ⟨1,784,15,784⟩, .vertical 22 ⟨0,1,1,785⟩, .vertical 23 ⟨1,48,1,24⟩, .vertical 23 ⟨1,52,1,49⟩]

def y96 : List Spot :=
  [.vertical 23 ⟨1,784,15,784⟩, .vertical 23 ⟨0,1,1,785⟩]

def y : List Spot :=
  ((y0 ++ (y16 ++ y32)) ++ ((y48 ++ y64) ++ (y80 ++ y96)))

def corner0 : List Spot :=
  [.corner ⟨0,1,1,1536⟩ ⟨0,1,1,96⟩, .corner ⟨0,1,1,3072⟩ ⟨1,96,1,48⟩, .corner ⟨1,3072,1,1536⟩ ⟨1,96,1,48⟩, .corner ⟨0,1,1,1536⟩ ⟨1,48,1,32⟩,
   .corner ⟨1,1536,1,768⟩ ⟨0,1,1,96⟩, .corner ⟨1,1536,1,768⟩ ⟨1,96,1,48⟩, .corner ⟨1,1536,1,768⟩ ⟨1,48,1,32⟩, .corner ⟨0,1,1,3072⟩ ⟨1,32,7,192⟩,
   .corner ⟨1,3072,1,1536⟩ ⟨1,32,7,192⟩, .corner ⟨1,1536,1,768⟩ ⟨1,32,7,192⟩, .corner ⟨0,1,1,3072⟩ ⟨7,192,1,24⟩, .corner ⟨1,3072,1,1536⟩ ⟨7,192,1,24⟩,
   .corner ⟨1,1536,1,768⟩ ⟨7,192,1,24⟩, .corner ⟨1,768,1,384⟩ ⟨0,1,1,96⟩, .corner ⟨1,768,1,384⟩ ⟨1,96,1,48⟩, .corner ⟨1,768,1,384⟩ ⟨1,48,5,192⟩]

def corner16 : List Spot :=
  [.corner ⟨1,768,1,384⟩ ⟨5,192,1,32⟩, .corner ⟨1,768,1,384⟩ ⟨1,32,1,24⟩, .corner ⟨1,384,1,192⟩ ⟨0,1,1,96⟩, .corner ⟨1,384,1,192⟩ ⟨1,96,1,48⟩,
   .corner ⟨1,384,1,192⟩ ⟨1,48,5,192⟩, .corner ⟨1,384,1,192⟩ ⟨5,192,1,32⟩, .corner ⟨1,384,1,192⟩ ⟨1,32,1,24⟩, .corner ⟨1,192,1,96⟩ ⟨0,1,1,96⟩,
   .corner ⟨1,192,1,96⟩ ⟨1,96,1,48⟩, .corner ⟨1,192,1,128⟩ ⟨1,48,5,192⟩, .corner ⟨1,192,5,768⟩ ⟨5,192,7,256⟩, .corner ⟨1,192,5,768⟩ ⟨7,256,11,384⟩,
   .corner ⟨5,768,1,128⟩ ⟨5,192,11,384⟩, .corner ⟨1,192,5,768⟩ ⟨11,384,1,32⟩, .corner ⟨5,768,1,128⟩ ⟨11,384,23,768⟩, .corner ⟨5,768,1,128⟩ ⟨23,768,1,32⟩]

def corner32 : List Spot :=
  [.corner ⟨1,128,1,96⟩ ⟨1,48,1,32⟩, .corner ⟨1,192,1,96⟩ ⟨1,32,1,24⟩, .corner ⟨1,96,5,384⟩ ⟨0,1,1,96⟩, .corner ⟨1,96,5,384⟩ ⟨1,96,1,48⟩,
   .corner ⟨1,96,5,384⟩ ⟨1,48,1,32⟩, .corner ⟨1,96,5,384⟩ ⟨1,32,1,24⟩, .corner ⟨5,384,1,64⟩ ⟨0,1,1,96⟩, .corner ⟨5,384,1,64⟩ ⟨1,96,1,48⟩,
   .corner ⟨5,384,1,64⟩ ⟨1,48,1,32⟩, .corner ⟨5,384,1,64⟩ ⟨1,32,1,24⟩, .corner ⟨1,64,7,384⟩ ⟨0,1,1,96⟩, .corner ⟨7,384,1,48⟩ ⟨0,1,1,96⟩,
   .corner ⟨1,64,1,48⟩ ⟨1,96,1,48⟩, .corner ⟨1,64,1,48⟩ ⟨1,48,1,32⟩, .corner ⟨1,64,7,384⟩ ⟨1,32,13,384⟩, .corner ⟨1,64,13,768⟩ ⟨13,384,9,256⟩]

def corner48 : List Spot :=
  [.corner ⟨1,64,13,768⟩ ⟨9,256,7,192⟩, .corner ⟨13,768,7,384⟩ ⟨13,384,7,192⟩, .corner ⟨7,384,1,48⟩ ⟨1,32,7,192⟩, .corner ⟨1,64,1,48⟩ ⟨7,192,1,24⟩,
   .corner ⟨1,48,5,192⟩ ⟨0,1,1,96⟩, .corner ⟨1,48,5,192⟩ ⟨1,96,1,48⟩, .corner ⟨1,48,5,192⟩ ⟨1,48,1,32⟩, .corner ⟨1,48,5,192⟩ ⟨1,32,7,192⟩,
   .corner ⟨1,48,17,768⟩ ⟨7,192,29,768⟩, .corner ⟨1,48,17,768⟩ ⟨29,768,5,128⟩, .corner ⟨17,768,3,128⟩ ⟨7,192,5,128⟩, .corner ⟨1,48,3,128⟩ ⟨5,128,1,24⟩,
   .corner ⟨3,128,5,192⟩ ⟨7,192,5,128⟩, .corner ⟨3,128,5,192⟩ ⟨5,128,31,768⟩, .corner ⟨3,128,19,768⟩ ⟨31,768,1,24⟩, .corner ⟨19,768,5,192⟩ ⟨31,768,1,24⟩]

def corner64 : List Spot :=
  [.corner ⟨5,192,1,32⟩ ⟨0,1,1,96⟩, .corner ⟨5,192,1,32⟩ ⟨1,96,1,48⟩, .corner ⟨5,192,1,32⟩ ⟨1,48,1,32⟩, .corner ⟨1,32,7,192⟩ ⟨0,1,1,96⟩,
   .corner ⟨1,32,7,192⟩ ⟨1,96,1,48⟩, .corner ⟨1,32,7,192⟩ ⟨1,48,1,32⟩, .corner ⟨7,192,1,24⟩ ⟨0,1,1,96⟩, .corner ⟨7,192,1,24⟩ ⟨1,96,1,48⟩,
   .corner ⟨7,192,1,24⟩ ⟨1,48,1,32⟩, .corner ⟨5,192,1,32⟩ ⟨1,32,7,192⟩, .corner ⟨5,192,11,384⟩ ⟨7,192,5,128⟩, .corner ⟨5,192,7,256⟩ ⟨5,128,31,768⟩,
   .corner ⟨7,256,11,384⟩ ⟨5,128,31,768⟩, .corner ⟨5,192,7,256⟩ ⟨31,768,1,24⟩, .corner ⟨7,256,11,384⟩ ⟨31,768,1,24⟩, .corner ⟨11,384,1,32⟩ ⟨7,192,1,24⟩]

def corner80 : List Spot :=
  [.corner ⟨1,32,7,192⟩ ⟨1,32,1,24⟩, .corner ⟨7,192,1,24⟩ ⟨1,32,1,24⟩]

def corner : List Spot :=
  ((corner0 ++ (corner16 ++ corner32)) ++ (corner48 ++ (corner64 ++ corner80)))

def entries : Wire.Area → List Spot
  | .four => Base.four ++ tailFour
  | .grid => Base.grid
  | .x => x
  | .y => y
  | .corner => corner

theorem fourEq : group .middle .four = entries .four :=
  rfl

theorem gridEq : group .middle .grid = entries .grid :=
  rfl

theorem xEq : group .middle .x = entries .x :=
  rfl

theorem yEq : group .middle .y = entries .y :=
  rfl

theorem cornerEq : group .middle .corner = entries .corner :=
  rfl

theorem agrees (a : Wire.Area) : group .middle a = entries a := by
  cases a
  · exact fourEq
  · exact gridEq
  · exact xEq
  · exact yEq
  · exact cornerEq

#print axioms agrees
end Erdos1020.Stamp.Pieces.Middle
