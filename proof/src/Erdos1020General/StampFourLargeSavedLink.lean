import Erdos1020General.StampFourLargeSaved
import Erdos1020General.StampFourLargeBase

/-! Shared four-large table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromFourLarge
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 2741 (fun i => monomial (numerPow i)) numerRows divs FourLarge.fetch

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

theorem coeff527 : every check 527 46 = true := by decide +kernel

theorem coeff573 : every check 573 86 = true := by decide +kernel

theorem coeff659 : every check 659 86 = true := by decide +kernel

theorem coeff745 : every check 745 86 = true := by decide +kernel

theorem coeff831 : every check 831 56 = true := by decide +kernel

theorem coeff887 : every check 887 86 = true := by decide +kernel

theorem coeff973 : every check 973 86 = true := by decide +kernel

theorem coeff1059 : every check 1059 37 = true := by decide +kernel

theorem coeff1096 : every check 1096 45 = true := by decide +kernel

theorem coeff1141 : every check 1141 63 = true := by decide +kernel

theorem coeff1204 : every check 1204 36 = true := by decide +kernel

theorem coeff1240 : every check 1240 39 = true := by decide +kernel

theorem coeff1279 : every check 1279 44 = true := by decide +kernel

theorem coeff1323 : every check 1323 86 = true := by decide +kernel

theorem coeff1409 : every check 1409 45 = true := by decide +kernel

theorem coeff1454 : every check 1454 13 = true := by decide +kernel

theorem coeff1467 : every check 1467 3 = true := by decide +kernel

theorem coeff1470 : every check 1470 2 = true := by decide +kernel

theorem coeff1472 : every check 1472 2 = true := by decide +kernel

theorem coeff1474 : every check 1474 4 = true := by decide +kernel

theorem coeff1478 : every check 1478 7 = true := by decide +kernel

theorem coeff1485 : every check 1485 4 = true := by decide +kernel

theorem coeff1489 : every check 1489 2 = true := by decide +kernel

theorem coeff1491 : every check 1491 4 = true := by decide +kernel

theorem coeff1495 : every check 1495 5 = true := by decide +kernel

theorem coeff1500 : every check 1500 36 = true := by decide +kernel

theorem coeff1536 : every check 1536 23 = true := by decide +kernel

theorem coeff1559 : every check 1559 33 = true := by decide +kernel

theorem coeff1592 : every check 1592 56 = true := by decide +kernel

theorem coeff1648 : every check 1648 59 = true := by decide +kernel

theorem coeff1707 : every check 1707 78 = true := by decide +kernel

theorem coeff1785 : every check 1785 70 = true := by decide +kernel

theorem coeff1855 : every check 1855 86 = true := by decide +kernel

theorem coeff1941 : every check 1941 46 = true := by decide +kernel

theorem coeff1987 : every check 1987 45 = true := by decide +kernel

theorem coeff2032 : every check 2032 33 = true := by decide +kernel

theorem coeff2065 : every check 2065 45 = true := by decide +kernel

theorem coeff2110 : every check 2110 35 = true := by decide +kernel

theorem coeff2145 : every check 2145 23 = true := by decide +kernel

theorem coeff2168 : every check 2168 26 = true := by decide +kernel

theorem coeff2194 : every check 2194 58 = true := by decide +kernel

theorem coeff2252 : every check 2252 34 = true := by decide +kernel

theorem coeff2286 : every check 2286 31 = true := by decide +kernel

theorem coeff2317 : every check 2317 30 = true := by decide +kernel

theorem coeff2347 : every check 2347 24 = true := by decide +kernel

theorem coeff2371 : every check 2371 20 = true := by decide +kernel

theorem coeff2391 : every check 2391 14 = true := by decide +kernel

theorem coeff2405 : every check 2405 5 = true := by decide +kernel

theorem coeff2410 : every check 2410 13 = true := by decide +kernel

theorem coeff2423 : every check 2423 12 = true := by decide +kernel

theorem coeff : every check 0 2435 = true :=
  (together (together (together (together (together (together coeff0 coeff63 rfl rfl) (together coeff75 coeff79 rfl rfl) rfl rfl) (together (together coeff81 coeff92 rfl rfl) (together coeff98 coeff109 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff195 coeff273 rfl rfl) (together coeff312 coeff398 rfl rfl) rfl rfl) (together (together coeff423 coeff476 rfl rfl) (together coeff509 coeff527 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff573 coeff659 rfl rfl) (together coeff745 coeff831 rfl rfl) rfl rfl) (together (together coeff887 coeff973 rfl rfl) (together coeff1059 coeff1096 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1141 coeff1204 rfl rfl) (together coeff1240 coeff1279 rfl rfl) rfl rfl) (together (together coeff1323 coeff1409 rfl rfl) (together coeff1454 coeff1467 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together (together coeff1470 coeff1472 rfl rfl) (together coeff1474 coeff1478 rfl rfl) rfl rfl) (together (together coeff1485 coeff1489 rfl rfl) (together coeff1491 coeff1495 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1500 coeff1536 rfl rfl) (together coeff1559 coeff1592 rfl rfl) rfl rfl) (together (together coeff1648 coeff1707 rfl rfl) (together coeff1785 coeff1855 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff1941 coeff1987 rfl rfl) (together coeff2032 coeff2065 rfl rfl) rfl rfl) (together (together coeff2110 coeff2145 rfl rfl) (together coeff2168 coeff2194 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff2252 coeff2286 rfl rfl) (together coeff2317 coeff2347 rfl rfl) rfl rfl) (together (together coeff2371 coeff2391 rfl rfl) (together coeff2405 (together coeff2410 coeff2423 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols FourLarge.cols 0 4 = true := by decide +kernel

theorem order4 : Archive.compare cols FourLarge.cols 4 9 = true := by decide +kernel

theorem order13 : Archive.compare cols FourLarge.cols 13 12 = true := by decide +kernel

theorem order25 : Archive.compare cols FourLarge.cols 25 10 = true := by decide +kernel

theorem order35 : Archive.compare cols FourLarge.cols 35 14 = true := by decide +kernel

theorem order49 : Archive.compare cols FourLarge.cols 49 14 = true := by decide +kernel

theorem order63 : Archive.compare cols FourLarge.cols 63 12 = true := by decide +kernel

theorem order75 : Archive.compare cols FourLarge.cols 75 25 = true := by decide +kernel

theorem order100 : Archive.compare cols FourLarge.cols 100 37 = true := by decide +kernel

theorem order137 : Archive.compare cols FourLarge.cols 137 20 = true := by decide +kernel

theorem order157 : Archive.compare cols FourLarge.cols 157 16 = true := by decide +kernel

theorem order173 : Archive.compare cols FourLarge.cols 173 18 = true := by decide +kernel

theorem order191 : Archive.compare cols FourLarge.cols 191 21 = true := by decide +kernel

theorem order212 : Archive.compare cols FourLarge.cols 212 32 = true := by decide +kernel

theorem order244 : Archive.compare cols FourLarge.cols 244 46 = true := by decide +kernel

theorem order290 : Archive.compare cols FourLarge.cols 290 53 = true := by decide +kernel

theorem order343 : Archive.compare cols FourLarge.cols 343 38 = true := by decide +kernel

theorem order381 : Archive.compare cols FourLarge.cols 381 48 = true := by decide +kernel

theorem order429 : Archive.compare cols FourLarge.cols 429 47 = true := by decide +kernel

theorem order476 : Archive.compare cols FourLarge.cols 476 62 = true := by decide +kernel

theorem order538 : Archive.compare cols FourLarge.cols 538 86 = true := by decide +kernel

theorem order624 : Archive.compare cols FourLarge.cols 624 86 = true := by decide +kernel

theorem order710 : Archive.compare cols FourLarge.cols 710 76 = true := by decide +kernel

theorem order786 : Archive.compare cols FourLarge.cols 786 27 = true := by decide +kernel

theorem order813 : Archive.compare cols FourLarge.cols 813 50 = true := by decide +kernel

theorem order863 : Archive.compare cols FourLarge.cols 863 57 = true := by decide +kernel

theorem order920 : Archive.compare cols FourLarge.cols 920 39 = true := by decide +kernel

theorem order959 : Archive.compare cols FourLarge.cols 959 68 = true := by decide +kernel

theorem order1027 : Archive.compare cols FourLarge.cols 1027 86 = true := by decide +kernel

theorem order1113 : Archive.compare cols FourLarge.cols 1113 86 = true := by decide +kernel

theorem order1199 : Archive.compare cols FourLarge.cols 1199 86 = true := by decide +kernel

theorem order1285 : Archive.compare cols FourLarge.cols 1285 86 = true := by decide +kernel

theorem order1371 : Archive.compare cols FourLarge.cols 1371 86 = true := by decide +kernel

theorem order1457 : Archive.compare cols FourLarge.cols 1457 86 = true := by decide +kernel

theorem order1543 : Archive.compare cols FourLarge.cols 1543 86 = true := by decide +kernel

theorem order1629 : Archive.compare cols FourLarge.cols 1629 86 = true := by decide +kernel

theorem order1715 : Archive.compare cols FourLarge.cols 1715 86 = true := by decide +kernel

theorem order1801 : Archive.compare cols FourLarge.cols 1801 86 = true := by decide +kernel

theorem order1887 : Archive.compare cols FourLarge.cols 1887 4 = true := by decide +kernel

theorem order : Archive.compare cols FourLarge.cols 0 1891 = true :=
  (Archive.combine (Archive.combine (Archive.combine (Archive.combine (Archive.combine order0 order4 rfl rfl) (Archive.combine order13 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order35 order49 rfl rfl) (Archive.combine order63 (Archive.combine order75 order100 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order137 order157 rfl rfl) (Archive.combine order173 (Archive.combine order191 order212 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order244 order290 rfl rfl) (Archive.combine order343 (Archive.combine order381 order429 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine (Archive.combine order476 order538 rfl rfl) (Archive.combine order624 (Archive.combine order710 order786 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order813 order863 rfl rfl) (Archive.combine order920 (Archive.combine order959 order1027 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order1113 order1199 rfl rfl) (Archive.combine order1285 (Archive.combine order1371 order1457 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order1543 order1629 rfl rfl) (Archive.combine order1715 (Archive.combine order1801 order1887 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = FourLarge.t := by
  have p := Archive.palette (n := 2741) (k := 2435)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := FourLarge.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout FourLarge.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromFourLarge
