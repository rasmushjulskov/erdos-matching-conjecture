import Erdos1020General.StampGridFarBase

/-! Generated row data for grid-far. -/
namespace Erdos1020.Stamp.GridFar
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 24 entries and 3278 terms before sharing.

def l2030_0 := line [33923862546,33957171241,33722408997,16206909695,17582559477,33990840353,17582575781]

theorem piece2030_0 : piece 4 .far pal ((pick bulk .grid .far 2030).getD []) 0 7 l2030_0 = true := by decide +kernel

def l2030_7 := line [33688895501,16173297801,17616232568,33756020748]

theorem piece2030_7 : piece 4 .far pal ((pick bulk .grid .far 2030).getD []) 7 4 l2030_7 = true := by decide +kernel

def l2030_11 := line [33554538522,33588334617,33789661211,34024333346,34057928742,34091335795,34125082742,17649713271]

theorem piece2030_11 : piece 4 .far pal ((pick bulk .grid .far 2030).getD []) 11 8 l2030_11 = true := by decide +kernel

def l2030_19 := line [33856671871,34158518405,15502250119,16911446182,16240369920]

theorem piece2030_19 : piece 4 .far pal ((pick bulk .grid .far 2030).getD []) 19 5 l2030_19 = true := by decide +kernel

def u2030 : Pocket.Fast.Batch := [((l2030_0 ++ l2030_7) ++ (l2030_11 ++ l2030_19))]

theorem a2030 : Numbered s 2030 1 24 u2030 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2030 : check bulk .grid .far pal 2030 u2030 = true :=
  from_pieces (piece_join (piece_join piece2030_0 piece2030_7 rfl) (piece_join piece2030_11 piece2030_19 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2030 : Interval .grid .far pal s 2030 1 24 u2030 :=
  Interval.direct r2030 a2030

-- 1 rows, 5 entries and 556 terms before sharing.

def u2031 : Pocket.Fast.Batch := [line [34192441348,17582628882,34225709059,34259271685,34292809742]]

theorem a2031 : Numbered s 2031 1 5 u2031 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2031 : check bulk .grid .far pal 2031 u2031 = true :=
  by decide +kernel

theorem b2031 : Interval .grid .far pal s 2031 1 5 u2031 :=
  Interval.direct r2031 a2031

def block0201 : Pocket.Fast.Batch :=
  (u2030 ++ u2031)

theorem proof0201 : Interval .grid .far pal s 2030 2 29 block0201 := by
  unfold block0201
  with_reducible_and_instances exact (Interval.join b2030 b2031 rfl)

#print axioms proof0201
end Erdos1020.Stamp.GridFar
