import Erdos1020General.StampMedBase

/-! Generated row data for the medium region in the two-parameter corner. -/
namespace Erdos1020.Stamp.CornerMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 2 rows, 14 entries and 1806 terms before sharing.
def u5049 : Pocket.Fast.Batch := [line [4160848938,3925893225,81671495755,81705047274,81738609545,81772152597,81805707030],line [3892405293,3791677157,16777519177,16810783981,16844383116,16877881111,16911435544]]

theorem a5049 : Numbered s 5049 2 14 u5049 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5049 : Interval .corner .medium pal s 5049 2 14 u5049 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5049

-- 3 rows, 21 entries and 1908 terms before sharing.
def u5051 : Pocket.Fast.Batch := [line [3892348654,3791664870,16777258716,16810772249,16844326683,16877881114,16911435548],line [3892368431,3791664871,16777396292,16810783983,16844346254,16877881117,16911435550],line [3892600909,3791668957,16777711679,16810786895,16844370006,16877883484,16911442017]]

theorem a5051 : Numbered s 5051 3 21 u5051 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5051 : Interval .corner .medium pal s 5051 3 21 u5051 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5051

-- 2 rows, 14 entries and 1806 terms before sharing.
def u5054 : Pocket.Fast.Batch := [line [4160893705,3925901435,81671495763,81705047280,81738609551,81772152607,81805707040],line [3892445966,3791677160,16777609297,16810783987,16844383122,16877881121,16911435554]]

theorem a5054 : Numbered s 5054 2 14 u5054 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5054 : Interval .corner .medium pal s 5054 2 14 u5054 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5054

-- 3 rows, 21 entries and 1908 terms before sharing.
def u5056 : Pocket.Fast.Batch := [line [3892348655,3791664873,16777250525,16810772259,16844326693,16877881124,16911435558],line [3892429591,3791673066,16777474117,16810783989,16844346260,16877881127,16911435560],line [3892400925,3791664875,16777416774,16810783990,16844346261,16877881129,16911435562]]

theorem a5056 : Numbered s 5056 3 21 u5056 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5056 : Interval .corner .medium pal s 5056 3 21 u5056 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5056

-- 2 rows, 14 entries and 1806 terms before sharing.
def u5059 : Pocket.Fast.Batch := [line [16777969710,3892785197,3791667343,16810795080,16844378192,16877891672,16911450205],line [4160831627,81671499835,3925894881,81705047262,81738613628,81772152619,81805707052]]

theorem a5059 : Numbered s 5059 2 14 u5059 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5059 : Interval .corner .medium pal s 5059 2 14 u5059 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5059

-- 3 rows, 21 entries and 1908 terms before sharing.
def u5061 : Pocket.Fast.Batch := [line [16778199043,3892748299,3791677164,16810783971,16844387202,16877881133,16911435566],line [3892338830,16777248911,3791664877,16810772271,16844326705,16877881136,16911435570],line [3892380716,3791673070,16777478215,16810783980,16844350347,16877881139,16911435572]]

theorem a5061 : Numbered s 5061 3 21 u5061 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b5061 : Interval .corner .medium pal s 5061 3 21 u5061 :=
  Interval.direct (w := markedFrame) (by decide +kernel) a5061

def block314 : Pocket.Fast.Batch :=
  ((u5049 ++ (u5051 ++ u5054)) ++ (u5056 ++ (u5059 ++ u5061)))

theorem proof314 : Interval .corner .medium pal s 5049 15 105 block314 :=
  (Interval.join (Interval.join b5049 (Interval.join b5051 b5054 rfl) rfl) (Interval.join b5056 (Interval.join b5059 b5061 rfl) rfl) rfl)

#print axioms proof314
end Erdos1020.Stamp.CornerMedium
