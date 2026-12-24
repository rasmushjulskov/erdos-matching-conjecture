import Erdos1020General.StampGridFarBase

/-! Generated row data for grid-far. -/
namespace Erdos1020.Stamp.GridFar
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 24 entries and 3739 terms before sharing.

def l2036_0 := line [35198873618,35232350249,34997538853,17112817919,16206942453,35266035745,16206962853]

theorem piece2036_0 : piece 4 .far pal ((pick bulk .grid .far 2036).getD []) 0 7 l2036_0 = true := by decide +kernel

def l2036_7 := line [34964004877,17616224393,15703523448]

theorem piece2036_7 : piece 4 .far pal ((pick bulk .grid .far 2036).getD []) 7 3 l2036_7 = true := by decide +kernel

def l2036_10 := line [35030925324,34829873178,34863661081]

theorem piece2036_10 : piece 4 .far pal ((pick bulk .grid .far 2036).getD []) 10 3 l2036_10 = true := by decide +kernel

def l2036_13 := line [35064643611,35299319842,35332980774,35366518899,35400208502,15737151607,35131854975,35433492613,17649709191,16240373926,17146437888]

theorem piece2036_13 : piece 4 .far pal ((pick bulk .grid .far 2036).getD []) 13 11 l2036_13 = true := by decide +kernel

def u2036 : Pocket.Fast.Batch := [((l2036_0 ++ l2036_7) ++ (l2036_10 ++ l2036_13))]

theorem a2036 : Numbered s 2036 1 24 u2036 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2036 : check bulk .grid .far pal 2036 u2036 = true :=
  from_pieces (piece_join (piece_join piece2036_0 piece2036_7 rfl) (piece_join piece2036_10 piece2036_13 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2036 : Interval .grid .far pal s 2036 1 24 u2036 :=
  Interval.direct r2036 a2036

def block0204 : Pocket.Fast.Batch :=
  u2036

theorem proof0204 : Interval .grid .far pal s 2036 1 24 block0204 := by
  unfold block0204
  with_reducible_and_instances exact b2036

#print axioms proof0204
end Erdos1020.Stamp.GridFar
