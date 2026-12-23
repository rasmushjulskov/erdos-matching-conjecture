import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 24 entries and 3276 terms before sharing.

def l2030_0 := line [34024382482,34058133545,33822924837,16307527935,17683300597,34091380769,17683382437]

theorem piece2030_0 : piece 4 .middle pal ((pick bulk .grid .middle 2030).getD []) 0 7 l2030_0 = true := by decide +kernel

def l2030_7 := line [33789902861,16274006153,17716756600,33856765964]

theorem piece2030_7 : piece 4 .middle pal ((pick bulk .grid .middle 2030).getD []) 7 4 l2030_7 = true := by decide +kernel

def l2030_11 := line [33655603226,33688870937,33890099227,34125099042,34158506022,34192244851,34225598582,17750392951]

theorem piece2030_11 : piece 4 .middle pal ((pick bulk .grid .middle 2030).getD []) 11 8 l2030_11 = true := by decide +kernel

def l2030_19 := line [33957142655,34259280005,15602888839,17012256934,16341115136]

theorem piece2030_19 : piece 4 .middle pal ((pick bulk .grid .middle 2030).getD []) 19 5 l2030_19 = true := by decide +kernel

def u2030 : Pocket.Fast.Batch := [((l2030_0 ++ l2030_7) ++ (l2030_11 ++ l2030_19))]

theorem a2030 : Numbered s 2030 1 24 u2030 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2030 : check bulk .grid .middle pal 2030 u2030 = true :=
  from_pieces (piece_join (piece_join piece2030_0 piece2030_7 rfl) (piece_join piece2030_11 piece2030_19 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2030 : Interval .grid .middle pal s 2030 1 24 u2030 :=
  Interval.direct r2030 a2030

-- 1 rows, 5 entries and 1023 terms before sharing.

def u2031 : Pocket.Fast.Batch := [line [34292899844,17683558418,34326794243,34359750661,34393427982]]

theorem a2031 : Numbered s 2031 1 5 u2031 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2031 : check bulk .grid .middle pal 2031 u2031 = true :=
  by decide +kernel

theorem b2031 : Interval .grid .middle pal s 2031 1 5 u2031 :=
  Interval.direct r2031 a2031

def block0201 : Pocket.Fast.Batch :=
  (u2030 ++ u2031)

theorem proof0201 : Interval .grid .middle pal s 2030 2 29 block0201 := by
  unfold block0201
  with_reducible_and_instances exact (Interval.join b2030 b2031 rfl)

#print axioms proof0201
end Erdos1020.Stamp.GridMiddle
