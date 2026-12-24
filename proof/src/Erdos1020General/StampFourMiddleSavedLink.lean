import Erdos1020General.StampFourMiddleSaved
import Erdos1020General.StampFourMiddleBase

/-! Shared four-middle table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromFourMiddle
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 1490 (fun i => monomial (numerPow i)) numerRows divs FourMiddle.fetch

theorem coeff0 : every check 0 59 = true := by decide +kernel

theorem coeff59 : every check 59 5 = true := by decide +kernel

theorem coeff64 : every check 64 11 = true := by decide +kernel

theorem coeff75 : every check 75 4 = true := by decide +kernel

theorem coeff79 : every check 79 2 = true := by decide +kernel

theorem coeff81 : every check 81 9 = true := by decide +kernel

theorem coeff90 : every check 90 6 = true := by decide +kernel

theorem coeff96 : every check 96 5 = true := by decide +kernel

theorem coeff101 : every check 101 53 = true := by decide +kernel

theorem coeff154 : every check 154 86 = true := by decide +kernel

theorem coeff240 : every check 240 75 = true := by decide +kernel

theorem coeff315 : every check 315 73 = true := by decide +kernel

theorem coeff388 : every check 388 54 = true := by decide +kernel

theorem coeff442 : every check 442 86 = true := by decide +kernel

theorem coeff528 : every check 528 82 = true := by decide +kernel

theorem coeff610 : every check 610 39 = true := by decide +kernel

theorem coeff649 : every check 649 51 = true := by decide +kernel

theorem coeff700 : every check 700 70 = true := by decide +kernel

theorem coeff770 : every check 770 28 = true := by decide +kernel

theorem coeff798 : every check 798 41 = true := by decide +kernel

theorem coeff839 : every check 839 53 = true := by decide +kernel

theorem coeff892 : every check 892 86 = true := by decide +kernel

theorem coeff978 : every check 978 22 = true := by decide +kernel

theorem coeff1000 : every check 1000 5 = true := by decide +kernel

theorem coeff1005 : every check 1005 8 = true := by decide +kernel

theorem coeff1013 : every check 1013 4 = true := by decide +kernel

theorem coeff1017 : every check 1017 2 = true := by decide +kernel

theorem coeff1019 : every check 1019 2 = true := by decide +kernel

theorem coeff1021 : every check 1021 4 = true := by decide +kernel

theorem coeff1025 : every check 1025 7 = true := by decide +kernel

theorem coeff1032 : every check 1032 4 = true := by decide +kernel

theorem coeff1036 : every check 1036 2 = true := by decide +kernel

theorem coeff1038 : every check 1038 2 = true := by decide +kernel

theorem coeff1040 : every check 1040 5 = true := by decide +kernel

theorem coeff1045 : every check 1045 19 = true := by decide +kernel

theorem coeff1064 : every check 1064 36 = true := by decide +kernel

theorem coeff : every check 0 1100 = true :=
  (together (together (together (together (together coeff0 coeff59 rfl rfl) (together coeff64 coeff75 rfl rfl) rfl rfl) (together (together coeff79 coeff81 rfl rfl) (together coeff90 (together coeff96 coeff101 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff154 coeff240 rfl rfl) (together coeff315 coeff388 rfl rfl) rfl rfl) (together (together coeff442 coeff528 rfl rfl) (together coeff610 (together coeff649 coeff700 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff770 coeff798 rfl rfl) (together coeff839 coeff892 rfl rfl) rfl rfl) (together (together coeff978 coeff1000 rfl rfl) (together coeff1005 (together coeff1013 coeff1017 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1019 coeff1021 rfl rfl) (together coeff1025 coeff1032 rfl rfl) rfl rfl) (together (together coeff1036 coeff1038 rfl rfl) (together coeff1040 (together coeff1045 coeff1064 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols FourMiddle.cols 0 12 = true := by decide +kernel

theorem order12 : Archive.compare cols FourMiddle.cols 12 13 = true := by decide +kernel

theorem order25 : Archive.compare cols FourMiddle.cols 25 12 = true := by decide +kernel

theorem order37 : Archive.compare cols FourMiddle.cols 37 23 = true := by decide +kernel

theorem order60 : Archive.compare cols FourMiddle.cols 60 10 = true := by decide +kernel

theorem order70 : Archive.compare cols FourMiddle.cols 70 21 = true := by decide +kernel

theorem order91 : Archive.compare cols FourMiddle.cols 91 43 = true := by decide +kernel

theorem order134 : Archive.compare cols FourMiddle.cols 134 45 = true := by decide +kernel

theorem order179 : Archive.compare cols FourMiddle.cols 179 50 = true := by decide +kernel

theorem order229 : Archive.compare cols FourMiddle.cols 229 51 = true := by decide +kernel

theorem order280 : Archive.compare cols FourMiddle.cols 280 51 = true := by decide +kernel

theorem order331 : Archive.compare cols FourMiddle.cols 331 55 = true := by decide +kernel

theorem order386 : Archive.compare cols FourMiddle.cols 386 62 = true := by decide +kernel

theorem order448 : Archive.compare cols FourMiddle.cols 448 86 = true := by decide +kernel

theorem order534 : Archive.compare cols FourMiddle.cols 534 68 = true := by decide +kernel

theorem order : Archive.compare cols FourMiddle.cols 0 602 = true :=
  (Archive.combine (Archive.combine (Archive.combine order0 (Archive.combine order12 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order37 order60 rfl rfl) (Archive.combine order70 order91 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order134 order179 rfl rfl) (Archive.combine order229 order280 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order331 order386 rfl rfl) (Archive.combine order448 order534 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = FourMiddle.t := by
  have p := Archive.palette (n := 1490) (k := 1100)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := FourMiddle.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout FourMiddle.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromFourMiddle
