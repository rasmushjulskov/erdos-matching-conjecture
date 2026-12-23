import Erdos1020General.StampCornerLargeSaved
import Erdos1020General.StampCornerLargeBase

/-! Shared corner-large table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromCornerLarge
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 2741 (fun i => monomial (numerPow i)) numerRows divs CornerLarge.fetch

theorem coeff0 : every check 0 63 = true := by decide +kernel

theorem coeff63 : every check 63 12 = true := by decide +kernel

theorem coeff75 : every check 75 4 = true := by decide +kernel

theorem coeff79 : every check 79 2 = true := by decide +kernel

theorem coeff81 : every check 81 11 = true := by decide +kernel

theorem coeff92 : every check 92 6 = true := by decide +kernel

theorem coeff98 : every check 98 11 = true := by decide +kernel

theorem coeff109 : every check 109 86 = true := by decide +kernel

theorem coeff195 : every check 195 78 = true := by decide +kernel

theorem coeff273 : every check 273 39 = true := by decide +kernel

theorem coeff312 : every check 312 86 = true := by decide +kernel

theorem coeff398 : every check 398 25 = true := by decide +kernel

theorem coeff423 : every check 423 53 = true := by decide +kernel

theorem coeff476 : every check 476 33 = true := by decide +kernel

theorem coeff509 : every check 509 18 = true := by decide +kernel

theorem coeff527 : every check 527 47 = true := by decide +kernel

theorem coeff574 : every check 574 86 = true := by decide +kernel

theorem coeff660 : every check 660 86 = true := by decide +kernel

theorem coeff746 : every check 746 86 = true := by decide +kernel

theorem coeff832 : every check 832 56 = true := by decide +kernel

theorem coeff888 : every check 888 86 = true := by decide +kernel

theorem coeff974 : every check 974 86 = true := by decide +kernel

theorem coeff1060 : every check 1060 37 = true := by decide +kernel

theorem coeff1097 : every check 1097 45 = true := by decide +kernel

theorem coeff1142 : every check 1142 63 = true := by decide +kernel

theorem coeff1205 : every check 1205 36 = true := by decide +kernel

theorem coeff1241 : every check 1241 39 = true := by decide +kernel

theorem coeff1280 : every check 1280 44 = true := by decide +kernel

theorem coeff1324 : every check 1324 86 = true := by decide +kernel

theorem coeff1410 : every check 1410 46 = true := by decide +kernel

theorem coeff1456 : every check 1456 13 = true := by decide +kernel

theorem coeff1469 : every check 1469 3 = true := by decide +kernel

theorem coeff1472 : every check 1472 2 = true := by decide +kernel

theorem coeff1474 : every check 1474 2 = true := by decide +kernel

theorem coeff1476 : every check 1476 4 = true := by decide +kernel

theorem coeff1480 : every check 1480 7 = true := by decide +kernel

theorem coeff1487 : every check 1487 4 = true := by decide +kernel

theorem coeff1491 : every check 1491 2 = true := by decide +kernel

theorem coeff1493 : every check 1493 4 = true := by decide +kernel

theorem coeff1497 : every check 1497 5 = true := by decide +kernel

theorem coeff1502 : every check 1502 36 = true := by decide +kernel

theorem coeff1538 : every check 1538 23 = true := by decide +kernel

theorem coeff1561 : every check 1561 33 = true := by decide +kernel

theorem coeff1594 : every check 1594 56 = true := by decide +kernel

theorem coeff1650 : every check 1650 59 = true := by decide +kernel

theorem coeff1709 : every check 1709 78 = true := by decide +kernel

theorem coeff1787 : every check 1787 70 = true := by decide +kernel

theorem coeff1857 : every check 1857 86 = true := by decide +kernel

theorem coeff1943 : every check 1943 46 = true := by decide +kernel

theorem coeff1989 : every check 1989 45 = true := by decide +kernel

theorem coeff2034 : every check 2034 33 = true := by decide +kernel

theorem coeff2067 : every check 2067 45 = true := by decide +kernel

theorem coeff2112 : every check 2112 35 = true := by decide +kernel

theorem coeff2147 : every check 2147 23 = true := by decide +kernel

theorem coeff2170 : every check 2170 26 = true := by decide +kernel

theorem coeff2196 : every check 2196 58 = true := by decide +kernel

theorem coeff2254 : every check 2254 34 = true := by decide +kernel

theorem coeff2288 : every check 2288 31 = true := by decide +kernel

theorem coeff2319 : every check 2319 30 = true := by decide +kernel

theorem coeff2349 : every check 2349 24 = true := by decide +kernel

theorem coeff2373 : every check 2373 20 = true := by decide +kernel

theorem coeff2393 : every check 2393 14 = true := by decide +kernel

theorem coeff2407 : every check 2407 5 = true := by decide +kernel

theorem coeff2412 : every check 2412 13 = true := by decide +kernel

theorem coeff2425 : every check 2425 12 = true := by decide +kernel

theorem coeff : every check 0 2437 = true :=
  (together (together (together (together (together (together coeff0 coeff63 rfl rfl) (together coeff75 coeff79 rfl rfl) rfl rfl) (together (together coeff81 coeff92 rfl rfl) (together coeff98 coeff109 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff195 coeff273 rfl rfl) (together coeff312 coeff398 rfl rfl) rfl rfl) (together (together coeff423 coeff476 rfl rfl) (together coeff509 coeff527 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff574 coeff660 rfl rfl) (together coeff746 coeff832 rfl rfl) rfl rfl) (together (together coeff888 coeff974 rfl rfl) (together coeff1060 coeff1097 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1142 coeff1205 rfl rfl) (together coeff1241 coeff1280 rfl rfl) rfl rfl) (together (together coeff1324 coeff1410 rfl rfl) (together coeff1456 coeff1469 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together (together coeff1472 coeff1474 rfl rfl) (together coeff1476 coeff1480 rfl rfl) rfl rfl) (together (together coeff1487 coeff1491 rfl rfl) (together coeff1493 coeff1497 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1502 coeff1538 rfl rfl) (together coeff1561 coeff1594 rfl rfl) rfl rfl) (together (together coeff1650 coeff1709 rfl rfl) (together coeff1787 coeff1857 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff1943 coeff1989 rfl rfl) (together coeff2034 coeff2067 rfl rfl) rfl rfl) (together (together coeff2112 coeff2147 rfl rfl) (together coeff2170 coeff2196 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff2254 coeff2288 rfl rfl) (together coeff2319 coeff2349 rfl rfl) rfl rfl) (together (together coeff2373 coeff2393 rfl rfl) (together coeff2407 (together coeff2412 coeff2425 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols CornerLarge.cols 0 4 = true := by decide +kernel

theorem order4 : Archive.compare cols CornerLarge.cols 4 9 = true := by decide +kernel

theorem order13 : Archive.compare cols CornerLarge.cols 13 12 = true := by decide +kernel

theorem order25 : Archive.compare cols CornerLarge.cols 25 10 = true := by decide +kernel

theorem order35 : Archive.compare cols CornerLarge.cols 35 13 = true := by decide +kernel

theorem order48 : Archive.compare cols CornerLarge.cols 48 14 = true := by decide +kernel

theorem order62 : Archive.compare cols CornerLarge.cols 62 9 = true := by decide +kernel

theorem order71 : Archive.compare cols CornerLarge.cols 71 16 = true := by decide +kernel

theorem order87 : Archive.compare cols CornerLarge.cols 87 40 = true := by decide +kernel

theorem order127 : Archive.compare cols CornerLarge.cols 127 28 = true := by decide +kernel

theorem order155 : Archive.compare cols CornerLarge.cols 155 17 = true := by decide +kernel

theorem order172 : Archive.compare cols CornerLarge.cols 172 11 = true := by decide +kernel

theorem order183 : Archive.compare cols CornerLarge.cols 183 10 = true := by decide +kernel

theorem order193 : Archive.compare cols CornerLarge.cols 193 23 = true := by decide +kernel

theorem order216 : Archive.compare cols CornerLarge.cols 216 37 = true := by decide +kernel

theorem order253 : Archive.compare cols CornerLarge.cols 253 41 = true := by decide +kernel

theorem order294 : Archive.compare cols CornerLarge.cols 294 66 = true := by decide +kernel

theorem order360 : Archive.compare cols CornerLarge.cols 360 39 = true := by decide +kernel

theorem order399 : Archive.compare cols CornerLarge.cols 399 63 = true := by decide +kernel

theorem order462 : Archive.compare cols CornerLarge.cols 462 63 = true := by decide +kernel

theorem order525 : Archive.compare cols CornerLarge.cols 525 70 = true := by decide +kernel

theorem order595 : Archive.compare cols CornerLarge.cols 595 86 = true := by decide +kernel

theorem order681 : Archive.compare cols CornerLarge.cols 681 86 = true := by decide +kernel

theorem order767 : Archive.compare cols CornerLarge.cols 767 30 = true := by decide +kernel

theorem order797 : Archive.compare cols CornerLarge.cols 797 30 = true := by decide +kernel

theorem order827 : Archive.compare cols CornerLarge.cols 827 71 = true := by decide +kernel

theorem order898 : Archive.compare cols CornerLarge.cols 898 40 = true := by decide +kernel

theorem order938 : Archive.compare cols CornerLarge.cols 938 39 = true := by decide +kernel

theorem order977 : Archive.compare cols CornerLarge.cols 977 86 = true := by decide +kernel

theorem order1063 : Archive.compare cols CornerLarge.cols 1063 82 = true := by decide +kernel

theorem order1145 : Archive.compare cols CornerLarge.cols 1145 86 = true := by decide +kernel

theorem order1231 : Archive.compare cols CornerLarge.cols 1231 86 = true := by decide +kernel

theorem order1317 : Archive.compare cols CornerLarge.cols 1317 86 = true := by decide +kernel

theorem order1403 : Archive.compare cols CornerLarge.cols 1403 86 = true := by decide +kernel

theorem order1489 : Archive.compare cols CornerLarge.cols 1489 86 = true := by decide +kernel

theorem order1575 : Archive.compare cols CornerLarge.cols 1575 86 = true := by decide +kernel

theorem order1661 : Archive.compare cols CornerLarge.cols 1661 86 = true := by decide +kernel

theorem order1747 : Archive.compare cols CornerLarge.cols 1747 86 = true := by decide +kernel

theorem order1833 : Archive.compare cols CornerLarge.cols 1833 58 = true := by decide +kernel

theorem order : Archive.compare cols CornerLarge.cols 0 1891 = true :=
  (Archive.combine (Archive.combine (Archive.combine (Archive.combine (Archive.combine order0 order4 rfl rfl) (Archive.combine order13 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order35 order48 rfl rfl) (Archive.combine order62 (Archive.combine order71 order87 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order127 order155 rfl rfl) (Archive.combine order172 (Archive.combine order183 order193 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order216 order253 rfl rfl) (Archive.combine order294 (Archive.combine order360 order399 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine (Archive.combine order462 order525 rfl rfl) (Archive.combine order595 (Archive.combine order681 order767 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order797 order827 rfl rfl) (Archive.combine order898 (Archive.combine order938 order977 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order1063 order1145 rfl rfl) (Archive.combine order1231 (Archive.combine order1317 order1403 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order1489 order1575 rfl rfl) (Archive.combine order1661 (Archive.combine order1747 order1833 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = CornerLarge.t := by
  have p := Archive.palette (n := 2741) (k := 2437)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := CornerLarge.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout CornerLarge.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromCornerLarge
