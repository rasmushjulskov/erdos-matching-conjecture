import Erdos1020General.StampGridFarBase

/-! Generated row data for grid-far. -/
namespace Erdos1020.Stamp.GridFar
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 14 entries and 2563 terms before sharing.

def l2035_0 := line [34963939332,34997592082,17616388137,16207048741]

theorem piece2035_0 : piece 4 .far pal ((pick bulk .grid .far 2035).getD []) 0 4 l2035_0 = true := by decide +kernel

def l2035_4 := line [35030937603,16207061025,34829844493,34863656972]

theorem piece2035_4 : piece 4 .far pal ((pick bulk .grid .far 2035).getD []) 4 4 l2035_4 = true := by decide +kernel

def l2035_8 := line [35064614926,35098046483,35131826203,35165069346,16240386163,17649762437]

theorem piece2035_8 : piece 4 .far pal ((pick bulk .grid .far 2035).getD []) 8 6 l2035_8 = true := by decide +kernel

def u2035 : Pocket.Fast.Batch := [(l2035_0 ++ (l2035_4 ++ l2035_8))]

theorem a2035 : Numbered s 2035 1 14 u2035 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2035 : check bulk .grid .far pal 2035 u2035 = true :=
  from_pieces (piece_join piece2035_0 (piece_join piece2035_4 piece2035_8 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2035 : Interval .grid .far pal s 2035 1 14 u2035 :=
  Interval.direct r2035 a2035

def block0203 : Pocket.Fast.Batch :=
  u2035

theorem proof0203 : Interval .grid .far pal s 2035 1 14 block0203 := by
  unfold block0203
  with_reducible_and_instances exact b2035

#print axioms proof0203
end Erdos1020.Stamp.GridFar
