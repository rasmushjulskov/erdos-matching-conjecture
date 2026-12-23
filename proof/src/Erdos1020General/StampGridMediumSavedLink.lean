import Erdos1020General.StampGridMediumSaved
import Erdos1020General.StampGridMediumBase

/-! Shared grid-medium table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromGridMedium
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 2741 (fun i => monomial (numerPow i)) numerRows divs GridMedium.fetch

theorem coeff0 : every check 0 63 = true := by decide +kernel

theorem coeff63 : every check 63 12 = true := by decide +kernel

theorem coeff75 : every check 75 4 = true := by decide +kernel

theorem coeff79 : every check 79 2 = true := by decide +kernel

theorem coeff81 : every check 81 11 = true := by decide +kernel

theorem coeff92 : every check 92 6 = true := by decide +kernel

theorem coeff98 : every check 98 11 = true := by decide +kernel

theorem coeff109 : every check 109 86 = true := by decide +kernel

theorem coeff195 : every check 195 84 = true := by decide +kernel

theorem coeff279 : every check 279 39 = true := by decide +kernel

theorem coeff318 : every check 318 86 = true := by decide +kernel

theorem coeff404 : every check 404 40 = true := by decide +kernel

theorem coeff444 : every check 444 57 = true := by decide +kernel

theorem coeff501 : every check 501 33 = true := by decide +kernel

theorem coeff534 : every check 534 19 = true := by decide +kernel

theorem coeff553 : every check 553 36 = true := by decide +kernel

theorem coeff589 : every check 589 86 = true := by decide +kernel

theorem coeff675 : every check 675 86 = true := by decide +kernel

theorem coeff761 : every check 761 86 = true := by decide +kernel

theorem coeff847 : every check 847 58 = true := by decide +kernel

theorem coeff905 : every check 905 86 = true := by decide +kernel

theorem coeff991 : every check 991 86 = true := by decide +kernel

theorem coeff1077 : every check 1077 41 = true := by decide +kernel

theorem coeff1118 : every check 1118 46 = true := by decide +kernel

theorem coeff1164 : every check 1164 64 = true := by decide +kernel

theorem coeff1228 : every check 1228 42 = true := by decide +kernel

theorem coeff1270 : every check 1270 33 = true := by decide +kernel

theorem coeff1303 : every check 1303 40 = true := by decide +kernel

theorem coeff1343 : every check 1343 86 = true := by decide +kernel

theorem coeff1429 : every check 1429 57 = true := by decide +kernel

theorem coeff1486 : every check 1486 12 = true := by decide +kernel

theorem coeff1498 : every check 1498 5 = true := by decide +kernel

theorem coeff1503 : every check 1503 2 = true := by decide +kernel

theorem coeff1505 : every check 1505 2 = true := by decide +kernel

theorem coeff1507 : every check 1507 4 = true := by decide +kernel

theorem coeff1511 : every check 1511 7 = true := by decide +kernel

theorem coeff1518 : every check 1518 4 = true := by decide +kernel

theorem coeff1522 : every check 1522 2 = true := by decide +kernel

theorem coeff1524 : every check 1524 4 = true := by decide +kernel

theorem coeff1528 : every check 1528 5 = true := by decide +kernel

theorem coeff1533 : every check 1533 36 = true := by decide +kernel

theorem coeff1569 : every check 1569 23 = true := by decide +kernel

theorem coeff1592 : every check 1592 33 = true := by decide +kernel

theorem coeff1625 : every check 1625 56 = true := by decide +kernel

theorem coeff1681 : every check 1681 59 = true := by decide +kernel

theorem coeff1740 : every check 1740 78 = true := by decide +kernel

theorem coeff1818 : every check 1818 70 = true := by decide +kernel

theorem coeff1888 : every check 1888 86 = true := by decide +kernel

theorem coeff1974 : every check 1974 46 = true := by decide +kernel

theorem coeff2020 : every check 2020 45 = true := by decide +kernel

theorem coeff2065 : every check 2065 33 = true := by decide +kernel

theorem coeff2098 : every check 2098 45 = true := by decide +kernel

theorem coeff2143 : every check 2143 35 = true := by decide +kernel

theorem coeff2178 : every check 2178 23 = true := by decide +kernel

theorem coeff2201 : every check 2201 26 = true := by decide +kernel

theorem coeff2227 : every check 2227 58 = true := by decide +kernel

theorem coeff2285 : every check 2285 34 = true := by decide +kernel

theorem coeff2319 : every check 2319 31 = true := by decide +kernel

theorem coeff2350 : every check 2350 30 = true := by decide +kernel

theorem coeff2380 : every check 2380 24 = true := by decide +kernel

theorem coeff2404 : every check 2404 20 = true := by decide +kernel

theorem coeff2424 : every check 2424 15 = true := by decide +kernel

theorem coeff2439 : every check 2439 5 = true := by decide +kernel

theorem coeff2444 : every check 2444 14 = true := by decide +kernel

theorem coeff2458 : every check 2458 12 = true := by decide +kernel

theorem coeff : every check 0 2470 = true :=
  (together (together (together (together (together (together coeff0 coeff63 rfl rfl) (together coeff75 coeff79 rfl rfl) rfl rfl) (together (together coeff81 coeff92 rfl rfl) (together coeff98 coeff109 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff195 coeff279 rfl rfl) (together coeff318 coeff404 rfl rfl) rfl rfl) (together (together coeff444 coeff501 rfl rfl) (together coeff534 coeff553 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff589 coeff675 rfl rfl) (together coeff761 coeff847 rfl rfl) rfl rfl) (together (together coeff905 coeff991 rfl rfl) (together coeff1077 coeff1118 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1164 coeff1228 rfl rfl) (together coeff1270 coeff1303 rfl rfl) rfl rfl) (together (together coeff1343 coeff1429 rfl rfl) (together coeff1486 coeff1498 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together (together coeff1503 coeff1505 rfl rfl) (together coeff1507 coeff1511 rfl rfl) rfl rfl) (together (together coeff1518 coeff1522 rfl rfl) (together coeff1524 coeff1528 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1533 coeff1569 rfl rfl) (together coeff1592 coeff1625 rfl rfl) rfl rfl) (together (together coeff1681 coeff1740 rfl rfl) (together coeff1818 coeff1888 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff1974 coeff2020 rfl rfl) (together coeff2065 coeff2098 rfl rfl) rfl rfl) (together (together coeff2143 coeff2178 rfl rfl) (together coeff2201 coeff2227 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff2285 coeff2319 rfl rfl) (together coeff2350 coeff2380 rfl rfl) rfl rfl) (together (together coeff2404 coeff2424 rfl rfl) (together coeff2439 (together coeff2444 coeff2458 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols GridMedium.cols 0 4 = true := by decide +kernel

theorem order4 : Archive.compare cols GridMedium.cols 4 9 = true := by decide +kernel

theorem order13 : Archive.compare cols GridMedium.cols 13 12 = true := by decide +kernel

theorem order25 : Archive.compare cols GridMedium.cols 25 10 = true := by decide +kernel

theorem order35 : Archive.compare cols GridMedium.cols 35 13 = true := by decide +kernel

theorem order48 : Archive.compare cols GridMedium.cols 48 14 = true := by decide +kernel

theorem order62 : Archive.compare cols GridMedium.cols 62 9 = true := by decide +kernel

theorem order71 : Archive.compare cols GridMedium.cols 71 16 = true := by decide +kernel

theorem order87 : Archive.compare cols GridMedium.cols 87 40 = true := by decide +kernel

theorem order127 : Archive.compare cols GridMedium.cols 127 27 = true := by decide +kernel

theorem order154 : Archive.compare cols GridMedium.cols 154 18 = true := by decide +kernel

theorem order172 : Archive.compare cols GridMedium.cols 172 11 = true := by decide +kernel

theorem order183 : Archive.compare cols GridMedium.cols 183 10 = true := by decide +kernel

theorem order193 : Archive.compare cols GridMedium.cols 193 23 = true := by decide +kernel

theorem order216 : Archive.compare cols GridMedium.cols 216 37 = true := by decide +kernel

theorem order253 : Archive.compare cols GridMedium.cols 253 41 = true := by decide +kernel

theorem order294 : Archive.compare cols GridMedium.cols 294 66 = true := by decide +kernel

theorem order360 : Archive.compare cols GridMedium.cols 360 39 = true := by decide +kernel

theorem order399 : Archive.compare cols GridMedium.cols 399 63 = true := by decide +kernel

theorem order462 : Archive.compare cols GridMedium.cols 462 63 = true := by decide +kernel

theorem order525 : Archive.compare cols GridMedium.cols 525 70 = true := by decide +kernel

theorem order595 : Archive.compare cols GridMedium.cols 595 86 = true := by decide +kernel

theorem order681 : Archive.compare cols GridMedium.cols 681 86 = true := by decide +kernel

theorem order767 : Archive.compare cols GridMedium.cols 767 30 = true := by decide +kernel

theorem order797 : Archive.compare cols GridMedium.cols 797 30 = true := by decide +kernel

theorem order827 : Archive.compare cols GridMedium.cols 827 71 = true := by decide +kernel

theorem order898 : Archive.compare cols GridMedium.cols 898 40 = true := by decide +kernel

theorem order938 : Archive.compare cols GridMedium.cols 938 39 = true := by decide +kernel

theorem order977 : Archive.compare cols GridMedium.cols 977 86 = true := by decide +kernel

theorem order1063 : Archive.compare cols GridMedium.cols 1063 82 = true := by decide +kernel

theorem order1145 : Archive.compare cols GridMedium.cols 1145 86 = true := by decide +kernel

theorem order1231 : Archive.compare cols GridMedium.cols 1231 86 = true := by decide +kernel

theorem order1317 : Archive.compare cols GridMedium.cols 1317 86 = true := by decide +kernel

theorem order1403 : Archive.compare cols GridMedium.cols 1403 86 = true := by decide +kernel

theorem order1489 : Archive.compare cols GridMedium.cols 1489 86 = true := by decide +kernel

theorem order1575 : Archive.compare cols GridMedium.cols 1575 86 = true := by decide +kernel

theorem order1661 : Archive.compare cols GridMedium.cols 1661 86 = true := by decide +kernel

theorem order1747 : Archive.compare cols GridMedium.cols 1747 86 = true := by decide +kernel

theorem order1833 : Archive.compare cols GridMedium.cols 1833 58 = true := by decide +kernel

theorem order : Archive.compare cols GridMedium.cols 0 1891 = true :=
  (Archive.combine (Archive.combine (Archive.combine (Archive.combine (Archive.combine order0 order4 rfl rfl) (Archive.combine order13 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order35 order48 rfl rfl) (Archive.combine order62 (Archive.combine order71 order87 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order127 order154 rfl rfl) (Archive.combine order172 (Archive.combine order183 order193 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order216 order253 rfl rfl) (Archive.combine order294 (Archive.combine order360 order399 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine (Archive.combine order462 order525 rfl rfl) (Archive.combine order595 (Archive.combine order681 order767 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order797 order827 rfl rfl) (Archive.combine order898 (Archive.combine order938 order977 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order1063 order1145 rfl rfl) (Archive.combine order1231 (Archive.combine order1317 order1403 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order1489 order1575 rfl rfl) (Archive.combine order1661 (Archive.combine order1747 order1833 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = GridMedium.t := by
  have p := Archive.palette (n := 2741) (k := 2470)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := GridMedium.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout GridMedium.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromGridMedium
