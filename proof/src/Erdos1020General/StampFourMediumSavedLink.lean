import Erdos1020General.StampFourMediumSaved
import Erdos1020General.StampFourMediumBase

/-! Shared four-medium table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromFourMedium
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 2741 (fun i => monomial (numerPow i)) numerRows divs FourMedium.fetch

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

theorem coeff847 : every check 847 56 = true := by decide +kernel

theorem coeff903 : every check 903 86 = true := by decide +kernel

theorem coeff989 : every check 989 86 = true := by decide +kernel

theorem coeff1075 : every check 1075 40 = true := by decide +kernel

theorem coeff1115 : every check 1115 45 = true := by decide +kernel

theorem coeff1160 : every check 1160 63 = true := by decide +kernel

theorem coeff1223 : every check 1223 42 = true := by decide +kernel

theorem coeff1265 : every check 1265 33 = true := by decide +kernel

theorem coeff1298 : every check 1298 40 = true := by decide +kernel

theorem coeff1338 : every check 1338 86 = true := by decide +kernel

theorem coeff1424 : every check 1424 57 = true := by decide +kernel

theorem coeff1481 : every check 1481 12 = true := by decide +kernel

theorem coeff1493 : every check 1493 5 = true := by decide +kernel

theorem coeff1498 : every check 1498 2 = true := by decide +kernel

theorem coeff1500 : every check 1500 2 = true := by decide +kernel

theorem coeff1502 : every check 1502 4 = true := by decide +kernel

theorem coeff1506 : every check 1506 7 = true := by decide +kernel

theorem coeff1513 : every check 1513 4 = true := by decide +kernel

theorem coeff1517 : every check 1517 2 = true := by decide +kernel

theorem coeff1519 : every check 1519 4 = true := by decide +kernel

theorem coeff1523 : every check 1523 5 = true := by decide +kernel

theorem coeff1528 : every check 1528 36 = true := by decide +kernel

theorem coeff1564 : every check 1564 23 = true := by decide +kernel

theorem coeff1587 : every check 1587 33 = true := by decide +kernel

theorem coeff1620 : every check 1620 56 = true := by decide +kernel

theorem coeff1676 : every check 1676 59 = true := by decide +kernel

theorem coeff1735 : every check 1735 78 = true := by decide +kernel

theorem coeff1813 : every check 1813 70 = true := by decide +kernel

theorem coeff1883 : every check 1883 86 = true := by decide +kernel

theorem coeff1969 : every check 1969 46 = true := by decide +kernel

theorem coeff2015 : every check 2015 45 = true := by decide +kernel

theorem coeff2060 : every check 2060 33 = true := by decide +kernel

theorem coeff2093 : every check 2093 45 = true := by decide +kernel

theorem coeff2138 : every check 2138 35 = true := by decide +kernel

theorem coeff2173 : every check 2173 23 = true := by decide +kernel

theorem coeff2196 : every check 2196 26 = true := by decide +kernel

theorem coeff2222 : every check 2222 58 = true := by decide +kernel

theorem coeff2280 : every check 2280 34 = true := by decide +kernel

theorem coeff2314 : every check 2314 31 = true := by decide +kernel

theorem coeff2345 : every check 2345 30 = true := by decide +kernel

theorem coeff2375 : every check 2375 24 = true := by decide +kernel

theorem coeff2399 : every check 2399 20 = true := by decide +kernel

theorem coeff2419 : every check 2419 15 = true := by decide +kernel

theorem coeff2434 : every check 2434 5 = true := by decide +kernel

theorem coeff2439 : every check 2439 14 = true := by decide +kernel

theorem coeff2453 : every check 2453 12 = true := by decide +kernel

theorem coeff : every check 0 2465 = true :=
  (together (together (together (together (together (together coeff0 coeff63 rfl rfl) (together coeff75 coeff79 rfl rfl) rfl rfl) (together (together coeff81 coeff92 rfl rfl) (together coeff98 coeff109 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff195 coeff279 rfl rfl) (together coeff318 coeff404 rfl rfl) rfl rfl) (together (together coeff444 coeff501 rfl rfl) (together coeff534 coeff553 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff589 coeff675 rfl rfl) (together coeff761 coeff847 rfl rfl) rfl rfl) (together (together coeff903 coeff989 rfl rfl) (together coeff1075 coeff1115 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1160 coeff1223 rfl rfl) (together coeff1265 coeff1298 rfl rfl) rfl rfl) (together (together coeff1338 coeff1424 rfl rfl) (together coeff1481 coeff1493 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together (together coeff1498 coeff1500 rfl rfl) (together coeff1502 coeff1506 rfl rfl) rfl rfl) (together (together coeff1513 coeff1517 rfl rfl) (together coeff1519 coeff1523 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1528 coeff1564 rfl rfl) (together coeff1587 coeff1620 rfl rfl) rfl rfl) (together (together coeff1676 coeff1735 rfl rfl) (together coeff1813 coeff1883 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff1969 coeff2015 rfl rfl) (together coeff2060 coeff2093 rfl rfl) rfl rfl) (together (together coeff2138 coeff2173 rfl rfl) (together coeff2196 coeff2222 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff2280 coeff2314 rfl rfl) (together coeff2345 coeff2375 rfl rfl) rfl rfl) (together (together coeff2399 coeff2419 rfl rfl) (together coeff2434 (together coeff2439 coeff2453 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols FourMedium.cols 0 4 = true := by decide +kernel

theorem order4 : Archive.compare cols FourMedium.cols 4 9 = true := by decide +kernel

theorem order13 : Archive.compare cols FourMedium.cols 13 12 = true := by decide +kernel

theorem order25 : Archive.compare cols FourMedium.cols 25 10 = true := by decide +kernel

theorem order35 : Archive.compare cols FourMedium.cols 35 13 = true := by decide +kernel

theorem order48 : Archive.compare cols FourMedium.cols 48 14 = true := by decide +kernel

theorem order62 : Archive.compare cols FourMedium.cols 62 9 = true := by decide +kernel

theorem order71 : Archive.compare cols FourMedium.cols 71 16 = true := by decide +kernel

theorem order87 : Archive.compare cols FourMedium.cols 87 40 = true := by decide +kernel

theorem order127 : Archive.compare cols FourMedium.cols 127 27 = true := by decide +kernel

theorem order154 : Archive.compare cols FourMedium.cols 154 18 = true := by decide +kernel

theorem order172 : Archive.compare cols FourMedium.cols 172 17 = true := by decide +kernel

theorem order189 : Archive.compare cols FourMedium.cols 189 21 = true := by decide +kernel

theorem order210 : Archive.compare cols FourMedium.cols 210 19 = true := by decide +kernel

theorem order229 : Archive.compare cols FourMedium.cols 229 52 = true := by decide +kernel

theorem order281 : Archive.compare cols FourMedium.cols 281 57 = true := by decide +kernel

theorem order338 : Archive.compare cols FourMedium.cols 338 34 = true := by decide +kernel

theorem order372 : Archive.compare cols FourMedium.cols 372 49 = true := by decide +kernel

theorem order421 : Archive.compare cols FourMedium.cols 421 48 = true := by decide +kernel

theorem order469 : Archive.compare cols FourMedium.cols 469 57 = true := by decide +kernel

theorem order526 : Archive.compare cols FourMedium.cols 526 86 = true := by decide +kernel

theorem order612 : Archive.compare cols FourMedium.cols 612 86 = true := by decide +kernel

theorem order698 : Archive.compare cols FourMedium.cols 698 86 = true := by decide +kernel

theorem order784 : Archive.compare cols FourMedium.cols 784 27 = true := by decide +kernel

theorem order811 : Archive.compare cols FourMedium.cols 811 40 = true := by decide +kernel

theorem order851 : Archive.compare cols FourMedium.cols 851 65 = true := by decide +kernel

theorem order916 : Archive.compare cols FourMedium.cols 916 39 = true := by decide +kernel

theorem order955 : Archive.compare cols FourMedium.cols 955 55 = true := by decide +kernel

theorem order1010 : Archive.compare cols FourMedium.cols 1010 86 = true := by decide +kernel

theorem order1096 : Archive.compare cols FourMedium.cols 1096 86 = true := by decide +kernel

theorem order1182 : Archive.compare cols FourMedium.cols 1182 86 = true := by decide +kernel

theorem order1268 : Archive.compare cols FourMedium.cols 1268 86 = true := by decide +kernel

theorem order1354 : Archive.compare cols FourMedium.cols 1354 86 = true := by decide +kernel

theorem order1440 : Archive.compare cols FourMedium.cols 1440 86 = true := by decide +kernel

theorem order1526 : Archive.compare cols FourMedium.cols 1526 86 = true := by decide +kernel

theorem order1612 : Archive.compare cols FourMedium.cols 1612 86 = true := by decide +kernel

theorem order1698 : Archive.compare cols FourMedium.cols 1698 86 = true := by decide +kernel

theorem order1784 : Archive.compare cols FourMedium.cols 1784 86 = true := by decide +kernel

theorem order1870 : Archive.compare cols FourMedium.cols 1870 21 = true := by decide +kernel

theorem order : Archive.compare cols FourMedium.cols 0 1891 = true :=
  (Archive.combine (Archive.combine (Archive.combine (Archive.combine (Archive.combine order0 order4 rfl rfl) (Archive.combine order13 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order35 order48 rfl rfl) (Archive.combine order62 (Archive.combine order71 order87 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order127 order154 rfl rfl) (Archive.combine order172 (Archive.combine order189 order210 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order229 order281 rfl rfl) (Archive.combine order338 (Archive.combine order372 order421 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine (Archive.combine order469 order526 rfl rfl) (Archive.combine order612 (Archive.combine order698 order784 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order811 order851 rfl rfl) (Archive.combine order916 (Archive.combine order955 order1010 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order1096 order1182 rfl rfl) (Archive.combine order1268 (Archive.combine order1354 order1440 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine order1526 order1612 rfl rfl) (Archive.combine order1698 (Archive.combine order1784 order1870 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = FourMedium.t := by
  have p := Archive.palette (n := 2741) (k := 2465)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := FourMedium.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout FourMedium.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromFourMedium
