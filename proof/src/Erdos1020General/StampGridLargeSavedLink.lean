import Erdos1020General.StampGridLargeSaved
import Erdos1020General.StampGridLargeBase

/-! Shared grid-large table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromGridLarge
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 2741 (fun i => monomial (numerPow i)) numerRows divs GridLarge.fetch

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

theorem coeff527 : every check 527 50 = true := by decide +kernel

theorem coeff577 : every check 577 86 = true := by decide +kernel

theorem coeff663 : every check 663 86 = true := by decide +kernel

theorem coeff749 : every check 749 86 = true := by decide +kernel

theorem coeff835 : every check 835 56 = true := by decide +kernel

theorem coeff891 : every check 891 86 = true := by decide +kernel

theorem coeff977 : every check 977 86 = true := by decide +kernel

theorem coeff1063 : every check 1063 37 = true := by decide +kernel

theorem coeff1100 : every check 1100 45 = true := by decide +kernel

theorem coeff1145 : every check 1145 63 = true := by decide +kernel

theorem coeff1208 : every check 1208 36 = true := by decide +kernel

theorem coeff1244 : every check 1244 39 = true := by decide +kernel

theorem coeff1283 : every check 1283 44 = true := by decide +kernel

theorem coeff1327 : every check 1327 86 = true := by decide +kernel

theorem coeff1413 : every check 1413 46 = true := by decide +kernel

theorem coeff1459 : every check 1459 13 = true := by decide +kernel

theorem coeff1472 : every check 1472 3 = true := by decide +kernel

theorem coeff1475 : every check 1475 2 = true := by decide +kernel

theorem coeff1477 : every check 1477 2 = true := by decide +kernel

theorem coeff1479 : every check 1479 4 = true := by decide +kernel

theorem coeff1483 : every check 1483 7 = true := by decide +kernel

theorem coeff1490 : every check 1490 4 = true := by decide +kernel

theorem coeff1494 : every check 1494 2 = true := by decide +kernel

theorem coeff1496 : every check 1496 4 = true := by decide +kernel

theorem coeff1500 : every check 1500 5 = true := by decide +kernel

theorem coeff1505 : every check 1505 36 = true := by decide +kernel

theorem coeff1541 : every check 1541 23 = true := by decide +kernel

theorem coeff1564 : every check 1564 33 = true := by decide +kernel

theorem coeff1597 : every check 1597 56 = true := by decide +kernel

theorem coeff1653 : every check 1653 59 = true := by decide +kernel

theorem coeff1712 : every check 1712 78 = true := by decide +kernel

theorem coeff1790 : every check 1790 70 = true := by decide +kernel

theorem coeff1860 : every check 1860 86 = true := by decide +kernel

theorem coeff1946 : every check 1946 46 = true := by decide +kernel

theorem coeff1992 : every check 1992 45 = true := by decide +kernel

theorem coeff2037 : every check 2037 33 = true := by decide +kernel

theorem coeff2070 : every check 2070 45 = true := by decide +kernel

theorem coeff2115 : every check 2115 35 = true := by decide +kernel

theorem coeff2150 : every check 2150 23 = true := by decide +kernel

theorem coeff2173 : every check 2173 26 = true := by decide +kernel

theorem coeff2199 : every check 2199 58 = true := by decide +kernel

theorem coeff2257 : every check 2257 34 = true := by decide +kernel

theorem coeff2291 : every check 2291 31 = true := by decide +kernel

theorem coeff2322 : every check 2322 30 = true := by decide +kernel

theorem coeff2352 : every check 2352 24 = true := by decide +kernel

theorem coeff2376 : every check 2376 20 = true := by decide +kernel

theorem coeff2396 : every check 2396 14 = true := by decide +kernel

theorem coeff2410 : every check 2410 5 = true := by decide +kernel

theorem coeff2415 : every check 2415 13 = true := by decide +kernel

theorem coeff2428 : every check 2428 12 = true := by decide +kernel

theorem coeff : every check 0 2440 = true :=
  (together (together (together (together (together (together coeff0 coeff63 rfl rfl) (together coeff75 coeff79 rfl rfl) rfl rfl) (together (together coeff81 coeff92 rfl rfl) (together coeff98 coeff109 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff195 coeff273 rfl rfl) (together coeff312 coeff398 rfl rfl) rfl rfl) (together (together coeff423 coeff476 rfl rfl) (together coeff509 coeff527 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff577 coeff663 rfl rfl) (together coeff749 coeff835 rfl rfl) rfl rfl) (together (together coeff891 coeff977 rfl rfl) (together coeff1063 coeff1100 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1145 coeff1208 rfl rfl) (together coeff1244 coeff1283 rfl rfl) rfl rfl) (together (together coeff1327 coeff1413 rfl rfl) (together coeff1459 coeff1472 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together (together coeff1475 coeff1477 rfl rfl) (together coeff1479 coeff1483 rfl rfl) rfl rfl) (together (together coeff1490 coeff1494 rfl rfl) (together coeff1496 coeff1500 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1505 coeff1541 rfl rfl) (together coeff1564 coeff1597 rfl rfl) rfl rfl) (together (together coeff1653 coeff1712 rfl rfl) (together coeff1790 coeff1860 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff1946 coeff1992 rfl rfl) (together coeff2037 coeff2070 rfl rfl) rfl rfl) (together (together coeff2115 coeff2150 rfl rfl) (together coeff2173 coeff2199 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff2257 coeff2291 rfl rfl) (together coeff2322 coeff2352 rfl rfl) rfl rfl) (together (together coeff2376 coeff2396 rfl rfl) (together coeff2410 (together coeff2415 coeff2428 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols GridLarge.cols 0 4 = true := by decide +kernel

theorem order4 : Archive.compare cols GridLarge.cols 4 9 = true := by decide +kernel

theorem order13 : Archive.compare cols GridLarge.cols 13 12 = true := by decide +kernel

theorem order25 : Archive.compare cols GridLarge.cols 25 10 = true := by decide +kernel

theorem order35 : Archive.compare cols GridLarge.cols 35 13 = true := by decide +kernel

theorem order48 : Archive.compare cols GridLarge.cols 48 14 = true := by decide +kernel

theorem order62 : Archive.compare cols GridLarge.cols 62 9 = true := by decide +kernel

theorem order71 : Archive.compare cols GridLarge.cols 71 16 = true := by decide +kernel

theorem order87 : Archive.compare cols GridLarge.cols 87 40 = true := by decide +kernel

theorem order127 : Archive.compare cols GridLarge.cols 127 28 = true := by decide +kernel

theorem order155 : Archive.compare cols GridLarge.cols 155 17 = true := by decide +kernel

theorem order172 : Archive.compare cols GridLarge.cols 172 11 = true := by decide +kernel

theorem order183 : Archive.compare cols GridLarge.cols 183 10 = true := by decide +kernel

theorem order193 : Archive.compare cols GridLarge.cols 193 23 = true := by decide +kernel

theorem order216 : Archive.compare cols GridLarge.cols 216 37 = true := by decide +kernel

theorem order253 : Archive.compare cols GridLarge.cols 253 41 = true := by decide +kernel

theorem order294 : Archive.compare cols GridLarge.cols 294 66 = true := by decide +kernel

theorem order360 : Archive.compare cols GridLarge.cols 360 39 = true := by decide +kernel

theorem order399 : Archive.compare cols GridLarge.cols 399 63 = true := by decide +kernel

theorem order462 : Archive.compare cols GridLarge.cols 462 63 = true := by decide +kernel

theorem order525 : Archive.compare cols GridLarge.cols 525 70 = true := by decide +kernel

theorem order595 : Archive.compare cols GridLarge.cols 595 86 = true := by decide +kernel

theorem order681 : Archive.compare cols GridLarge.cols 681 86 = true := by decide +kernel

theorem order767 : Archive.compare cols GridLarge.cols 767 30 = true := by decide +kernel

theorem order797 : Archive.compare cols GridLarge.cols 797 30 = true := by decide +kernel

theorem order827 : Archive.compare cols GridLarge.cols 827 71 = true := by decide +kernel

theorem order898 : Archive.compare cols GridLarge.cols 898 40 = true := by decide +kernel

theorem order938 : Archive.compare cols GridLarge.cols 938 39 = true := by decide +kernel

theorem order977 : Archive.compare cols GridLarge.cols 977 86 = true := by decide +kernel

theorem order1063 : Archive.compare cols GridLarge.cols 1063 82 = true := by decide +kernel

theorem order1145 : Archive.compare cols GridLarge.cols 1145 86 = true := by decide +kernel

theorem order1231 : Archive.compare cols GridLarge.cols 1231 86 = true := by decide +kernel

theorem order1317 : Archive.compare cols GridLarge.cols 1317 86 = true := by decide +kernel

theorem order1403 : Archive.compare cols GridLarge.cols 1403 86 = true := by decide +kernel

theorem order1489 : Archive.compare cols GridLarge.cols 1489 86 = true := by decide +kernel

theorem order1575 : Archive.compare cols GridLarge.cols 1575 86 = true := by decide +kernel

theorem order1661 : Archive.compare cols GridLarge.cols 1661 86 = true := by decide +kernel

theorem order1747 : Archive.compare cols GridLarge.cols 1747 86 = true := by decide +kernel

theorem order1833 : Archive.compare cols GridLarge.cols 1833 58 = true := by decide +kernel

theorem order : Archive.compare cols GridLarge.cols 0 1891 = true :=
  (Archive.combine (Archive.combine (Archive.combine (Archive.combine (Archive.combine order0 order4 rfl rfl) (Archive.combine order13 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order35 order48 rfl rfl) (Archive.combine order62 (Archive.combine order71 order87 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order127 order155 rfl rfl) (Archive.combine order172 (Archive.combine order183 order193 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order216 order253 rfl rfl) (Archive.combine order294 (Archive.combine order360 order399 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine (Archive.combine order462 order525 rfl rfl) (Archive.combine order595 (Archive.combine order681 order767 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order797 order827 rfl rfl) (Archive.combine order898 (Archive.combine order938 order977 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order1063 order1145 rfl rfl) (Archive.combine order1231 (Archive.combine order1317 order1403 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order1489 order1575 rfl rfl) (Archive.combine order1661 (Archive.combine order1747 order1833 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = GridLarge.t := by
  have p := Archive.palette (n := 2741) (k := 2440)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := GridLarge.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout GridLarge.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromGridLarge
