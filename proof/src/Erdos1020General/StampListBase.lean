import Erdos1020General.StampCollect

/-! Explicit parameter lists generated from the archived headers. -/
namespace Erdos1020.Stamp.Pieces.Base
open Erdos1020.Domains Slice.Traces.Moments Dyad
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

def four0 : List Spot :=
  [.fixed 2 3, .fixed 2 4, .fixed 2 5, .fixed 2 6,
   .fixed 2 7, .fixed 2 8, .fixed 2 9, .fixed 2 10,
   .fixed 2 11, .fixed 2 12, .fixed 2 13, .fixed 2 14,
   .fixed 2 15, .fixed 2 16, .fixed 2 17, .fixed 2 18]

def four16 : List Spot :=
  [.fixed 2 19, .fixed 2 20, .fixed 2 21, .fixed 2 22,
   .fixed 2 23, .fixed 3 3, .fixed 3 4, .fixed 3 5,
   .fixed 3 6, .fixed 3 7, .fixed 3 8, .fixed 3 9,
   .fixed 3 10, .fixed 3 11, .fixed 3 12, .fixed 3 13]

def four32 : List Spot :=
  [.fixed 3 14, .fixed 3 15, .fixed 3 16, .fixed 3 17,
   .fixed 3 18, .fixed 3 19, .fixed 3 20, .fixed 3 21,
   .fixed 3 22, .fixed 3 23]

def four : List Spot :=
  (four0 ++ (four16 ++ four32))

def grid0 : List Spot :=
  [.fixed 4 3, .fixed 4 4, .fixed 4 5, .fixed 4 6,
   .fixed 4 7, .fixed 4 8, .fixed 4 9, .fixed 4 10,
   .fixed 4 11, .fixed 4 12, .fixed 4 13, .fixed 4 14,
   .fixed 4 15, .fixed 4 16, .fixed 4 17, .fixed 4 18]

def grid16 : List Spot :=
  [.fixed 4 19, .fixed 4 20, .fixed 4 21, .fixed 4 22,
   .fixed 4 23, .fixed 5 3, .fixed 5 4, .fixed 5 5,
   .fixed 5 6, .fixed 5 7, .fixed 5 8, .fixed 5 9,
   .fixed 5 10, .fixed 5 11, .fixed 5 12, .fixed 5 13]

def grid32 : List Spot :=
  [.fixed 5 14, .fixed 5 15, .fixed 5 16, .fixed 5 17,
   .fixed 5 18, .fixed 5 19, .fixed 5 20, .fixed 5 21,
   .fixed 5 22, .fixed 5 23, .fixed 6 3, .fixed 6 4,
   .fixed 6 5, .fixed 6 6, .fixed 6 7, .fixed 6 8]

def grid48 : List Spot :=
  [.fixed 6 9, .fixed 6 10, .fixed 6 11, .fixed 6 12,
   .fixed 6 13, .fixed 6 14, .fixed 6 15, .fixed 6 16,
   .fixed 6 17, .fixed 6 18, .fixed 6 19, .fixed 6 20,
   .fixed 6 21, .fixed 6 22, .fixed 6 23, .fixed 7 3]

def grid64 : List Spot :=
  [.fixed 7 4, .fixed 7 5, .fixed 7 6, .fixed 7 7,
   .fixed 7 8, .fixed 7 9, .fixed 7 10, .fixed 7 11,
   .fixed 7 12, .fixed 7 13, .fixed 7 14, .fixed 7 15,
   .fixed 7 16, .fixed 7 17, .fixed 7 18, .fixed 7 19]

def grid80 : List Spot :=
  [.fixed 7 20, .fixed 7 21, .fixed 7 22, .fixed 7 23,
   .fixed 8 3, .fixed 8 4, .fixed 8 5, .fixed 8 6,
   .fixed 8 7, .fixed 8 8, .fixed 8 9, .fixed 8 10,
   .fixed 8 11, .fixed 8 12, .fixed 8 13, .fixed 8 14]

def grid96 : List Spot :=
  [.fixed 8 15, .fixed 8 16, .fixed 8 17, .fixed 8 18,
   .fixed 8 19, .fixed 8 20, .fixed 8 21, .fixed 8 22,
   .fixed 8 23, .fixed 9 3, .fixed 9 4, .fixed 9 5,
   .fixed 9 6, .fixed 9 7, .fixed 9 8, .fixed 9 9]

def grid112 : List Spot :=
  [.fixed 9 10, .fixed 9 11, .fixed 9 12, .fixed 9 13,
   .fixed 9 14, .fixed 9 15, .fixed 9 16, .fixed 9 17,
   .fixed 9 18, .fixed 9 19, .fixed 9 20, .fixed 9 21,
   .fixed 9 22, .fixed 9 23, .fixed 10 3, .fixed 10 4]

def grid128 : List Spot :=
  [.fixed 10 5, .fixed 10 6, .fixed 10 7, .fixed 10 8,
   .fixed 10 9, .fixed 10 10, .fixed 10 11, .fixed 10 12,
   .fixed 10 13, .fixed 10 14, .fixed 10 15, .fixed 10 16,
   .fixed 10 17, .fixed 10 18, .fixed 10 19, .fixed 10 20]

def grid144 : List Spot :=
  [.fixed 10 21, .fixed 10 22, .fixed 10 23, .fixed 11 3,
   .fixed 11 4, .fixed 11 5, .fixed 11 6, .fixed 11 7,
   .fixed 11 8, .fixed 11 9, .fixed 11 10, .fixed 11 11,
   .fixed 11 12, .fixed 11 13, .fixed 11 14, .fixed 11 15]

def grid160 : List Spot :=
  [.fixed 11 16, .fixed 11 17, .fixed 11 18, .fixed 11 19,
   .fixed 11 20, .fixed 11 21, .fixed 11 22, .fixed 11 23,
   .fixed 12 3, .fixed 12 4, .fixed 12 5, .fixed 12 6,
   .fixed 12 7, .fixed 12 8, .fixed 12 9, .fixed 12 10]

def grid176 : List Spot :=
  [.fixed 12 11, .fixed 12 12, .fixed 12 13, .fixed 12 14,
   .fixed 12 15, .fixed 12 16, .fixed 12 17, .fixed 12 18,
   .fixed 12 19, .fixed 12 20, .fixed 12 21, .fixed 12 22,
   .fixed 12 23, .fixed 13 3, .fixed 13 4, .fixed 13 5]

def grid192 : List Spot :=
  [.fixed 13 6, .fixed 13 7, .fixed 13 8, .fixed 13 9,
   .fixed 13 10, .fixed 13 11, .fixed 13 12, .fixed 13 13,
   .fixed 13 14, .fixed 13 15, .fixed 13 16, .fixed 13 17,
   .fixed 13 18, .fixed 13 19, .fixed 13 20, .fixed 13 21]

def grid208 : List Spot :=
  [.fixed 13 22, .fixed 13 23, .fixed 14 3, .fixed 14 4,
   .fixed 14 5, .fixed 14 6, .fixed 14 7, .fixed 14 8,
   .fixed 14 9, .fixed 14 10, .fixed 14 11, .fixed 14 12,
   .fixed 14 13, .fixed 14 14, .fixed 14 15, .fixed 14 16]

def grid224 : List Spot :=
  [.fixed 14 17, .fixed 14 18, .fixed 14 19, .fixed 14 20,
   .fixed 14 21, .fixed 14 22, .fixed 14 23, .fixed 15 3,
   .fixed 15 4, .fixed 15 5, .fixed 15 6, .fixed 15 7,
   .fixed 15 8, .fixed 15 9, .fixed 15 10, .fixed 15 11]

def grid240 : List Spot :=
  [.fixed 15 12, .fixed 15 13, .fixed 15 14, .fixed 15 15,
   .fixed 15 16, .fixed 15 17, .fixed 15 18, .fixed 15 19,
   .fixed 15 20, .fixed 15 21, .fixed 15 22, .fixed 15 23,
   .fixed 16 3, .fixed 16 4, .fixed 16 5, .fixed 16 6]

def grid256 : List Spot :=
  [.fixed 16 7, .fixed 16 8, .fixed 16 9, .fixed 16 10,
   .fixed 16 11, .fixed 16 12, .fixed 16 13, .fixed 16 14,
   .fixed 16 15, .fixed 16 16, .fixed 16 17, .fixed 16 18,
   .fixed 16 19, .fixed 16 20, .fixed 16 21, .fixed 16 22]

def grid272 : List Spot :=
  [.fixed 16 23, .fixed 17 3, .fixed 17 4, .fixed 17 5,
   .fixed 17 6, .fixed 17 7, .fixed 17 8, .fixed 17 9,
   .fixed 17 10, .fixed 17 11, .fixed 17 12, .fixed 17 13,
   .fixed 17 14, .fixed 17 15, .fixed 17 16, .fixed 17 17]

def grid288 : List Spot :=
  [.fixed 17 18, .fixed 17 19, .fixed 17 20, .fixed 17 21,
   .fixed 17 22, .fixed 17 23, .fixed 18 3, .fixed 18 4,
   .fixed 18 5, .fixed 18 6, .fixed 18 7, .fixed 18 8,
   .fixed 18 9, .fixed 18 10, .fixed 18 11, .fixed 18 12]

def grid304 : List Spot :=
  [.fixed 18 13, .fixed 18 14, .fixed 18 15, .fixed 18 16,
   .fixed 18 17, .fixed 18 18, .fixed 18 19, .fixed 18 20,
   .fixed 18 21, .fixed 18 22, .fixed 18 23, .fixed 19 3,
   .fixed 19 4, .fixed 19 5, .fixed 19 6, .fixed 19 7]

def grid320 : List Spot :=
  [.fixed 19 8, .fixed 19 9, .fixed 19 10, .fixed 19 11,
   .fixed 19 12, .fixed 19 13, .fixed 19 14, .fixed 19 15,
   .fixed 19 16, .fixed 19 17, .fixed 19 18, .fixed 19 19,
   .fixed 19 20, .fixed 19 21, .fixed 19 22, .fixed 19 23]

def grid336 : List Spot :=
  [.fixed 20 3, .fixed 20 4, .fixed 20 5, .fixed 20 6,
   .fixed 20 7, .fixed 20 8, .fixed 20 9, .fixed 20 10,
   .fixed 20 11, .fixed 20 12, .fixed 20 13, .fixed 20 14,
   .fixed 20 15, .fixed 20 16, .fixed 20 17, .fixed 20 18]

def grid352 : List Spot :=
  [.fixed 20 19, .fixed 20 20, .fixed 20 21, .fixed 20 22,
   .fixed 20 23, .fixed 21 3, .fixed 21 4, .fixed 21 5,
   .fixed 21 6, .fixed 21 7, .fixed 21 8, .fixed 21 9,
   .fixed 21 10, .fixed 21 11, .fixed 21 12, .fixed 21 13]

def grid368 : List Spot :=
  [.fixed 21 14, .fixed 21 15, .fixed 21 16, .fixed 21 17,
   .fixed 21 18, .fixed 21 19, .fixed 21 20, .fixed 21 21,
   .fixed 21 22, .fixed 21 23, .fixed 22 3, .fixed 22 4,
   .fixed 22 5, .fixed 22 6, .fixed 22 7, .fixed 22 8]

def grid384 : List Spot :=
  [.fixed 22 9, .fixed 22 10, .fixed 22 11, .fixed 22 12,
   .fixed 22 13, .fixed 22 14, .fixed 22 15, .fixed 22 16,
   .fixed 22 17, .fixed 22 18, .fixed 22 19, .fixed 22 20,
   .fixed 22 21, .fixed 22 22, .fixed 22 23, .fixed 23 3]

def grid400 : List Spot :=
  [.fixed 23 4, .fixed 23 5, .fixed 23 6, .fixed 23 7,
   .fixed 23 8, .fixed 23 9, .fixed 23 10, .fixed 23 11,
   .fixed 23 12, .fixed 23 13, .fixed 23 14, .fixed 23 15,
   .fixed 23 16, .fixed 23 17, .fixed 23 18, .fixed 23 19]

def grid416 : List Spot :=
  [.fixed 23 20, .fixed 23 21, .fixed 23 22, .fixed 23 23]

def grid : List Spot :=
  ((((grid0 ++ (grid16 ++ grid32)) ++ (grid48 ++ (grid64 ++ grid80))) ++ ((grid96 ++ (grid112 ++ grid128)) ++ ((grid144 ++ grid160) ++ (grid176 ++ grid192)))) ++ (((grid208 ++ (grid224 ++ grid240)) ++ ((grid256 ++ grid272) ++ (grid288 ++ grid304))) ++ ((grid320 ++ (grid336 ++ grid352)) ++ ((grid368 ++ grid384) ++ (grid400 ++ grid416)))))

end Erdos1020.Stamp.Pieces.Base
