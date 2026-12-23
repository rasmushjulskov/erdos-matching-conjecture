import Erdos1020General.StampMedSaved
import Erdos1020General.StampMedBase

/-! Shared corner medium table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.Medium
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 2741 (fun i => monomial (numerPow i)) numerRows divs CornerMedium.fetch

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

theorem coeff847 : every check 847 55 = true := by decide +kernel

theorem coeff902 : every check 902 86 = true := by decide +kernel

theorem coeff988 : every check 988 86 = true := by decide +kernel

theorem coeff1074 : every check 1074 41 = true := by decide +kernel

theorem coeff1115 : every check 1115 46 = true := by decide +kernel

theorem coeff1161 : every check 1161 64 = true := by decide +kernel

theorem coeff1225 : every check 1225 42 = true := by decide +kernel

theorem coeff1267 : every check 1267 33 = true := by decide +kernel

theorem coeff1300 : every check 1300 40 = true := by decide +kernel

theorem coeff1340 : every check 1340 86 = true := by decide +kernel

theorem coeff1426 : every check 1426 57 = true := by decide +kernel

theorem coeff1483 : every check 1483 12 = true := by decide +kernel

theorem coeff1495 : every check 1495 5 = true := by decide +kernel

theorem coeff1500 : every check 1500 2 = true := by decide +kernel

theorem coeff1502 : every check 1502 2 = true := by decide +kernel

theorem coeff1504 : every check 1504 4 = true := by decide +kernel

theorem coeff1508 : every check 1508 7 = true := by decide +kernel

theorem coeff1515 : every check 1515 4 = true := by decide +kernel

theorem coeff1519 : every check 1519 2 = true := by decide +kernel

theorem coeff1521 : every check 1521 4 = true := by decide +kernel

theorem coeff1525 : every check 1525 5 = true := by decide +kernel

theorem coeff1530 : every check 1530 36 = true := by decide +kernel

theorem coeff1566 : every check 1566 23 = true := by decide +kernel

theorem coeff1589 : every check 1589 33 = true := by decide +kernel

theorem coeff1622 : every check 1622 56 = true := by decide +kernel

theorem coeff1678 : every check 1678 59 = true := by decide +kernel

theorem coeff1737 : every check 1737 78 = true := by decide +kernel

theorem coeff1815 : every check 1815 70 = true := by decide +kernel

theorem coeff1885 : every check 1885 86 = true := by decide +kernel

theorem coeff1971 : every check 1971 46 = true := by decide +kernel

theorem coeff2017 : every check 2017 45 = true := by decide +kernel

theorem coeff2062 : every check 2062 33 = true := by decide +kernel

theorem coeff2095 : every check 2095 45 = true := by decide +kernel

theorem coeff2140 : every check 2140 35 = true := by decide +kernel

theorem coeff2175 : every check 2175 23 = true := by decide +kernel

theorem coeff2198 : every check 2198 26 = true := by decide +kernel

theorem coeff2224 : every check 2224 58 = true := by decide +kernel

theorem coeff2282 : every check 2282 34 = true := by decide +kernel

theorem coeff2316 : every check 2316 31 = true := by decide +kernel

theorem coeff2347 : every check 2347 30 = true := by decide +kernel

theorem coeff2377 : every check 2377 24 = true := by decide +kernel

theorem coeff2401 : every check 2401 20 = true := by decide +kernel

theorem coeff2421 : every check 2421 15 = true := by decide +kernel

theorem coeff2436 : every check 2436 5 = true := by decide +kernel

theorem coeff2441 : every check 2441 14 = true := by decide +kernel

theorem coeff2455 : every check 2455 12 = true := by decide +kernel

theorem coeff : every check 0 2467 = true :=
  (together (together (together (together (together (together coeff0 coeff63 rfl rfl) (together coeff75 coeff79 rfl rfl) rfl rfl) (together (together coeff81 coeff92 rfl rfl) (together coeff98 coeff109 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff195 coeff279 rfl rfl) (together coeff318 coeff404 rfl rfl) rfl rfl) (together (together coeff444 coeff501 rfl rfl) (together coeff534 coeff553 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff589 coeff675 rfl rfl) (together coeff761 coeff847 rfl rfl) rfl rfl) (together (together coeff902 coeff988 rfl rfl) (together coeff1074 coeff1115 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1161 coeff1225 rfl rfl) (together coeff1267 coeff1300 rfl rfl) rfl rfl) (together (together coeff1340 coeff1426 rfl rfl) (together coeff1483 coeff1495 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together (together coeff1500 coeff1502 rfl rfl) (together coeff1504 coeff1508 rfl rfl) rfl rfl) (together (together coeff1515 coeff1519 rfl rfl) (together coeff1521 coeff1525 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1530 coeff1566 rfl rfl) (together coeff1589 coeff1622 rfl rfl) rfl rfl) (together (together coeff1678 coeff1737 rfl rfl) (together coeff1815 coeff1885 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff1971 coeff2017 rfl rfl) (together coeff2062 coeff2095 rfl rfl) rfl rfl) (together (together coeff2140 coeff2175 rfl rfl) (together coeff2198 coeff2224 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff2282 coeff2316 rfl rfl) (together coeff2347 coeff2377 rfl rfl) rfl rfl) (together (together coeff2401 coeff2421 rfl rfl) (together coeff2436 (together coeff2441 coeff2455 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols CornerMedium.cols 0 4 = true := by decide +kernel

theorem order4 : Archive.compare cols CornerMedium.cols 4 9 = true := by decide +kernel

theorem order13 : Archive.compare cols CornerMedium.cols 13 12 = true := by decide +kernel

theorem order25 : Archive.compare cols CornerMedium.cols 25 10 = true := by decide +kernel

theorem order35 : Archive.compare cols CornerMedium.cols 35 13 = true := by decide +kernel

theorem order48 : Archive.compare cols CornerMedium.cols 48 14 = true := by decide +kernel

theorem order62 : Archive.compare cols CornerMedium.cols 62 9 = true := by decide +kernel

theorem order71 : Archive.compare cols CornerMedium.cols 71 16 = true := by decide +kernel

theorem order87 : Archive.compare cols CornerMedium.cols 87 40 = true := by decide +kernel

theorem order127 : Archive.compare cols CornerMedium.cols 127 27 = true := by decide +kernel

theorem order154 : Archive.compare cols CornerMedium.cols 154 18 = true := by decide +kernel

theorem order172 : Archive.compare cols CornerMedium.cols 172 11 = true := by decide +kernel

theorem order183 : Archive.compare cols CornerMedium.cols 183 10 = true := by decide +kernel

theorem order193 : Archive.compare cols CornerMedium.cols 193 23 = true := by decide +kernel

theorem order216 : Archive.compare cols CornerMedium.cols 216 37 = true := by decide +kernel

theorem order253 : Archive.compare cols CornerMedium.cols 253 41 = true := by decide +kernel

theorem order294 : Archive.compare cols CornerMedium.cols 294 66 = true := by decide +kernel

theorem order360 : Archive.compare cols CornerMedium.cols 360 39 = true := by decide +kernel

theorem order399 : Archive.compare cols CornerMedium.cols 399 63 = true := by decide +kernel

theorem order462 : Archive.compare cols CornerMedium.cols 462 63 = true := by decide +kernel

theorem order525 : Archive.compare cols CornerMedium.cols 525 70 = true := by decide +kernel

theorem order595 : Archive.compare cols CornerMedium.cols 595 86 = true := by decide +kernel

theorem order681 : Archive.compare cols CornerMedium.cols 681 86 = true := by decide +kernel

theorem order767 : Archive.compare cols CornerMedium.cols 767 30 = true := by decide +kernel

theorem order797 : Archive.compare cols CornerMedium.cols 797 30 = true := by decide +kernel

theorem order827 : Archive.compare cols CornerMedium.cols 827 71 = true := by decide +kernel

theorem order898 : Archive.compare cols CornerMedium.cols 898 40 = true := by decide +kernel

theorem order938 : Archive.compare cols CornerMedium.cols 938 39 = true := by decide +kernel

theorem order977 : Archive.compare cols CornerMedium.cols 977 86 = true := by decide +kernel

theorem order1063 : Archive.compare cols CornerMedium.cols 1063 82 = true := by decide +kernel

theorem order1145 : Archive.compare cols CornerMedium.cols 1145 86 = true := by decide +kernel

theorem order1231 : Archive.compare cols CornerMedium.cols 1231 86 = true := by decide +kernel

theorem order1317 : Archive.compare cols CornerMedium.cols 1317 86 = true := by decide +kernel

theorem order1403 : Archive.compare cols CornerMedium.cols 1403 86 = true := by decide +kernel

theorem order1489 : Archive.compare cols CornerMedium.cols 1489 86 = true := by decide +kernel

theorem order1575 : Archive.compare cols CornerMedium.cols 1575 86 = true := by decide +kernel

theorem order1661 : Archive.compare cols CornerMedium.cols 1661 86 = true := by decide +kernel

theorem order1747 : Archive.compare cols CornerMedium.cols 1747 86 = true := by decide +kernel

theorem order1833 : Archive.compare cols CornerMedium.cols 1833 58 = true := by decide +kernel

theorem order : Archive.compare cols CornerMedium.cols 0 1891 = true :=
  (Archive.combine (Archive.combine (Archive.combine (Archive.combine (Archive.combine order0 order4 rfl rfl) (Archive.combine order13 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order35 order48 rfl rfl) (Archive.combine order62 (Archive.combine order71 order87 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order127 order154 rfl rfl) (Archive.combine order172 (Archive.combine order183 order193 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order216 order253 rfl rfl) (Archive.combine order294 (Archive.combine order360 order399 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine (Archive.combine order462 order525 rfl rfl) (Archive.combine order595 (Archive.combine order681 order767 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order797 order827 rfl rfl) (Archive.combine order898 (Archive.combine order938 order977 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order1063 order1145 rfl rfl) (Archive.combine order1231 (Archive.combine order1317 order1403 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order1489 order1575 rfl rfl) (Archive.combine order1661 (Archive.combine order1747 order1833 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = CornerMedium.t := by
  have p := Archive.palette (n := 2741) (k := 2467)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := CornerMedium.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout CornerMedium.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.Medium
