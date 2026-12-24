import Erdos1020General.StampMedBase

/-! Generated row data for the medium region in the two-parameter corner. -/
namespace Erdos1020.Stamp.CornerMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 7 entries and 1170 terms before sharing.
def u5039 : Pocket.Fast.Batch := [line [4161048635,81671516212,3925930087,81705046092,81738612820,81772167258,81805725791]]

theorem a5039 : Numbered s 5039 1 7 u5039 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5039 : Interval .corner .medium pal s 5039 1 7 u5039 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5039

-- 1 rows, 7 entries and 1825 terms before sharing.
def u5040 : Pocket.Fast.Batch := [line [81839285118,81872834615,4026548373,81906397301,81939968135,81973479169,82007033602]]

theorem a5040 : Numbered s 5040 1 7 u5040 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5040 : Interval .corner .medium pal s 5040 1 7 u5040 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5040

-- 2 rows, 14 entries and 1806 terms before sharing.
def u5041 : Pocket.Fast.Batch := [line [16778321924,3892854787,3791704205,16810823754,16844435538,16877891673,16911450206],line [4160865315,81671512151,3925897368,81705047265,81738609536,81772152579,81805707012]]

theorem a5041 : Numbered s 5041 2 14 u5041 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5041 : Interval .corner .medium pal s 5041 2 14 u5041 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5041

-- 2 rows, 14 entries and 1272 terms before sharing.
def u5043 : Pocket.Fast.Batch := [line [16778047660,3892854968,3791668962,16810783972,16844383107,16877881093,16911435526],line [3892351119,16777269302,3791659065,16810772231,16844326665,16877881096,16911435530]]

theorem a5043 : Numbered s 5043 2 14 u5043 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5043 : Interval .corner .medium pal s 5043 2 14 u5043 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5043

-- 2 rows, 14 entries and 1806 terms before sharing.
def u5045 : Pocket.Fast.Batch := [line [4160792289,81671495783,3925886688,81705042034,81738596484,81772152587,81805707020],line [3892348652,16777293965,3791668963,16810772237,16844326671,16877881102,16911435536]]

theorem a5045 : Numbered s 5045 2 14 u5045 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5045 : Interval .corner .medium pal s 5045 2 14 u5045 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5045

-- 2 rows, 14 entries and 1272 terms before sharing.
def u5047 : Pocket.Fast.Batch := [line [3892336365,16777248825,3791656676,16810772241,16844326675,16877881106,16911435540],line [3892580423,3791668956,16777728062,16810786894,16844365909,16877887579,16911442016]]

theorem a5047 : Numbered s 5047 2 14 u5047 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5047 : Interval .corner .medium pal s 5047 2 14 u5047 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5047

def block313 : Pocket.Fast.Batch :=
  ((u5039 ++ (u5040 ++ u5041)) ++ (u5043 ++ (u5045 ++ u5047)))

theorem proof313 : Interval .corner .medium pal s 5039 10 70 block313 :=
  (Interval.join (Interval.join b5039 (Interval.join b5040 b5041 rfl) rfl) (Interval.join b5043 (Interval.join b5045 b5047 rfl) rfl) rfl)

#print axioms proof313
end Erdos1020.Stamp.CornerMedium
