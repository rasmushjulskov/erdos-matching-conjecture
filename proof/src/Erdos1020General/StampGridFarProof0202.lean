import Erdos1020General.StampGridFarBase

/-! Generated row data for grid-far. -/
namespace Erdos1020.Stamp.GridFar
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 14 entries and 1901 terms before sharing.

def l2032_0 := line [34326720516,34359750674,16173363241,17582563365,34393591811,17582587937,34192494605]

theorem piece2032_0 : piece 4 .far pal ((pick bulk .grid .far 2032).getD []) 0 7 l2032_0 = true := by decide +kernel

def l2032_7 := line [34225717260,34426953742,34460602387,34494042139,34527748130,16911458419,15502282885]

theorem piece2032_7 : piece 4 .far pal ((pick bulk .grid .far 2032).getD []) 7 7 l2032_7 = true := by decide +kernel

def u2032 : Pocket.Fast.Batch := [(l2032_0 ++ l2032_7)]

theorem a2032 : Numbered s 2032 1 14 u2032 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2032 : check bulk .grid .far pal 2032 u2032 = true :=
  from_pieces (piece_join piece2032_0 piece2032_7 rfl) (by decide +kernel) (by decide +kernel)

theorem b2032 : Interval .grid .far pal s 2032 1 14 u2032 :=
  Interval.direct r2032 a2032

-- 1 rows, 24 entries and 2724 terms before sharing.

def l2033_0 := line [34561253394,34594983977,34359754789,16206905599,17582555381,34628190241,17582571685,34326781965,16173293705,17616228472]

theorem piece2033_0 : piece 4 .far pal ((pick bulk .grid .far 2033).getD []) 0 10 l2033_0 = true := by decide +kernel

def l2033_10 := line [34393575436,34192597018,34225729561,34426966043,34661933090]

theorem piece2033_10 : piece 4 .far pal ((pick bulk .grid .far 2033).getD []) 10 5 l2033_10 = true := by decide +kernel

def l2033_15 := line [34695356454,34729078899,34762473590,17649709175,34494054527,34796163205,15502246023,16911442086,16240365824]

theorem piece2033_15 : piece 4 .far pal ((pick bulk .grid .far 2033).getD []) 15 9 l2033_15 = true := by decide +kernel

def u2033 : Pocket.Fast.Batch := [(l2033_0 ++ (l2033_10 ++ l2033_15))]

theorem a2033 : Numbered s 2033 1 24 u2033 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2033 : check bulk .grid .far pal 2033 u2033 = true :=
  from_pieces (piece_join piece2033_0 (piece_join piece2033_10 piece2033_15 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2033 : Interval .grid .far pal s 2033 1 24 u2033 :=
  Interval.direct r2033 a2033

-- 1 rows, 5 entries and 821 terms before sharing.

def u2034 : Pocket.Fast.Batch := [line [34829770756,16207106066,34863624195,34896633861,34930356238]]

theorem a2034 : Numbered s 2034 1 5 u2034 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2034 : check bulk .grid .far pal 2034 u2034 = true :=
  by decide +kernel

theorem b2034 : Interval .grid .far pal s 2034 1 5 u2034 :=
  Interval.direct r2034 a2034

def block0202 : Pocket.Fast.Batch :=
  (u2032 ++ (u2033 ++ u2034))

theorem proof0202 : Interval .grid .far pal s 2032 3 43 block0202 := by
  unfold block0202
  with_reducible_and_instances exact (Interval.join b2032 (Interval.join b2033 b2034 rfl) rfl)

#print axioms proof0202
end Erdos1020.Stamp.GridFar
