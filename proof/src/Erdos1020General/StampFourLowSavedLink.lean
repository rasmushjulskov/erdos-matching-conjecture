import Erdos1020General.StampFourLowSaved
import Erdos1020General.StampFourLowBase

/-! Shared four-low table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromFourLow
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 1490 (fun i => monomial (numerPow i)) numerRows divs FourLow.fetch

theorem coeff0 : every check 0 63 = true := by decide +kernel

theorem coeff63 : every check 63 12 = true := by decide +kernel

theorem coeff75 : every check 75 4 = true := by decide +kernel

theorem coeff79 : every check 79 2 = true := by decide +kernel

theorem coeff81 : every check 81 11 = true := by decide +kernel

theorem coeff92 : every check 92 6 = true := by decide +kernel

theorem coeff98 : every check 98 11 = true := by decide +kernel

theorem coeff109 : every check 109 86 = true := by decide +kernel

theorem coeff195 : every check 195 86 = true := by decide +kernel

theorem coeff281 : every check 281 86 = true := by decide +kernel

theorem coeff367 : every check 367 57 = true := by decide +kernel

theorem coeff424 : every check 424 86 = true := by decide +kernel

theorem coeff510 : every check 510 86 = true := by decide +kernel

theorem coeff596 : every check 596 38 = true := by decide +kernel

theorem coeff634 : every check 634 47 = true := by decide +kernel

theorem coeff681 : every check 681 60 = true := by decide +kernel

theorem coeff741 : every check 741 41 = true := by decide +kernel

theorem coeff782 : every check 782 33 = true := by decide +kernel

theorem coeff815 : every check 815 40 = true := by decide +kernel

theorem coeff855 : every check 855 86 = true := by decide +kernel

theorem coeff941 : every check 941 59 = true := by decide +kernel

theorem coeff1000 : every check 1000 12 = true := by decide +kernel

theorem coeff1012 : every check 1012 5 = true := by decide +kernel

theorem coeff1017 : every check 1017 2 = true := by decide +kernel

theorem coeff1019 : every check 1019 2 = true := by decide +kernel

theorem coeff1021 : every check 1021 4 = true := by decide +kernel

theorem coeff1025 : every check 1025 7 = true := by decide +kernel

theorem coeff1032 : every check 1032 4 = true := by decide +kernel

theorem coeff1036 : every check 1036 2 = true := by decide +kernel

theorem coeff1038 : every check 1038 4 = true := by decide +kernel

theorem coeff1042 : every check 1042 5 = true := by decide +kernel

theorem coeff1047 : every check 1047 37 = true := by decide +kernel

theorem coeff1084 : every check 1084 16 = true := by decide +kernel

theorem coeff : every check 0 1100 = true :=
  (together (together (together (together (together coeff0 coeff63 rfl rfl) (together coeff75 coeff79 rfl rfl) rfl rfl) (together (together coeff81 coeff92 rfl rfl) (together coeff98 coeff109 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff195 coeff281 rfl rfl) (together coeff367 coeff424 rfl rfl) rfl rfl) (together (together coeff510 coeff596 rfl rfl) (together coeff634 coeff681 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff741 coeff782 rfl rfl) (together coeff815 coeff855 rfl rfl) rfl rfl) (together (together coeff941 coeff1000 rfl rfl) (together coeff1012 coeff1017 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1019 coeff1021 rfl rfl) (together coeff1025 coeff1032 rfl rfl) rfl rfl) (together (together coeff1036 coeff1038 rfl rfl) (together coeff1042 (together coeff1047 coeff1084 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols FourLow.cols 0 12 = true := by decide +kernel

theorem order12 : Archive.compare cols FourLow.cols 12 13 = true := by decide +kernel

theorem order25 : Archive.compare cols FourLow.cols 25 12 = true := by decide +kernel

theorem order37 : Archive.compare cols FourLow.cols 37 23 = true := by decide +kernel

theorem order60 : Archive.compare cols FourLow.cols 60 10 = true := by decide +kernel

theorem order70 : Archive.compare cols FourLow.cols 70 21 = true := by decide +kernel

theorem order91 : Archive.compare cols FourLow.cols 91 43 = true := by decide +kernel

theorem order134 : Archive.compare cols FourLow.cols 134 45 = true := by decide +kernel

theorem order179 : Archive.compare cols FourLow.cols 179 50 = true := by decide +kernel

theorem order229 : Archive.compare cols FourLow.cols 229 51 = true := by decide +kernel

theorem order280 : Archive.compare cols FourLow.cols 280 51 = true := by decide +kernel

theorem order331 : Archive.compare cols FourLow.cols 331 55 = true := by decide +kernel

theorem order386 : Archive.compare cols FourLow.cols 386 62 = true := by decide +kernel

theorem order448 : Archive.compare cols FourLow.cols 448 86 = true := by decide +kernel

theorem order534 : Archive.compare cols FourLow.cols 534 68 = true := by decide +kernel

theorem order : Archive.compare cols FourLow.cols 0 602 = true :=
  (Archive.combine (Archive.combine (Archive.combine order0 (Archive.combine order12 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order37 order60 rfl rfl) (Archive.combine order70 order91 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order134 order179 rfl rfl) (Archive.combine order229 order280 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order331 order386 rfl rfl) (Archive.combine order448 order534 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = FourLow.t := by
  have p := Archive.palette (n := 1490) (k := 1100)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := FourLow.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout FourLow.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromFourLow
