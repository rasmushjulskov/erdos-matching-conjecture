import Erdos1020General.StampGridMiddleSaved
import Erdos1020General.StampGridMiddleBase

/-! Shared grid-middle table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromGridMiddle
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 1490 (fun i => monomial (numerPow i)) numerRows divs GridMiddle.fetch

theorem coeff0 : every check 0 59 = true := by decide +kernel

theorem coeff59 : every check 59 5 = true := by decide +kernel

theorem coeff64 : every check 64 11 = true := by decide +kernel

theorem coeff75 : every check 75 4 = true := by decide +kernel

theorem coeff79 : every check 79 2 = true := by decide +kernel

theorem coeff81 : every check 81 9 = true := by decide +kernel

theorem coeff90 : every check 90 6 = true := by decide +kernel

theorem coeff96 : every check 96 5 = true := by decide +kernel

theorem coeff101 : every check 101 62 = true := by decide +kernel

theorem coeff163 : every check 163 86 = true := by decide +kernel

theorem coeff249 : every check 249 75 = true := by decide +kernel

theorem coeff324 : every check 324 73 = true := by decide +kernel

theorem coeff397 : every check 397 54 = true := by decide +kernel

theorem coeff451 : every check 451 86 = true := by decide +kernel

theorem coeff537 : every check 537 82 = true := by decide +kernel

theorem coeff619 : every check 619 39 = true := by decide +kernel

theorem coeff658 : every check 658 51 = true := by decide +kernel

theorem coeff709 : every check 709 70 = true := by decide +kernel

theorem coeff779 : every check 779 28 = true := by decide +kernel

theorem coeff807 : every check 807 41 = true := by decide +kernel

theorem coeff848 : every check 848 53 = true := by decide +kernel

theorem coeff901 : every check 901 86 = true := by decide +kernel

theorem coeff987 : every check 987 22 = true := by decide +kernel

theorem coeff1009 : every check 1009 5 = true := by decide +kernel

theorem coeff1014 : every check 1014 8 = true := by decide +kernel

theorem coeff1022 : every check 1022 4 = true := by decide +kernel

theorem coeff1026 : every check 1026 2 = true := by decide +kernel

theorem coeff1028 : every check 1028 2 = true := by decide +kernel

theorem coeff1030 : every check 1030 4 = true := by decide +kernel

theorem coeff1034 : every check 1034 7 = true := by decide +kernel

theorem coeff1041 : every check 1041 4 = true := by decide +kernel

theorem coeff1045 : every check 1045 2 = true := by decide +kernel

theorem coeff1047 : every check 1047 2 = true := by decide +kernel

theorem coeff1049 : every check 1049 5 = true := by decide +kernel

theorem coeff1054 : every check 1054 19 = true := by decide +kernel

theorem coeff1073 : every check 1073 36 = true := by decide +kernel

theorem coeff : every check 0 1109 = true :=
  (together (together (together (together (together coeff0 coeff59 rfl rfl) (together coeff64 coeff75 rfl rfl) rfl rfl) (together (together coeff79 coeff81 rfl rfl) (together coeff90 (together coeff96 coeff101 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff163 coeff249 rfl rfl) (together coeff324 coeff397 rfl rfl) rfl rfl) (together (together coeff451 coeff537 rfl rfl) (together coeff619 (together coeff658 coeff709 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff779 coeff807 rfl rfl) (together coeff848 coeff901 rfl rfl) rfl rfl) (together (together coeff987 coeff1009 rfl rfl) (together coeff1014 (together coeff1022 coeff1026 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1028 coeff1030 rfl rfl) (together coeff1034 coeff1041 rfl rfl) rfl rfl) (together (together coeff1045 coeff1047 rfl rfl) (together coeff1049 (together coeff1054 coeff1073 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols GridMiddle.cols 0 12 = true := by decide +kernel

theorem order12 : Archive.compare cols GridMiddle.cols 12 13 = true := by decide +kernel

theorem order25 : Archive.compare cols GridMiddle.cols 25 12 = true := by decide +kernel

theorem order37 : Archive.compare cols GridMiddle.cols 37 16 = true := by decide +kernel

theorem order53 : Archive.compare cols GridMiddle.cols 53 8 = true := by decide +kernel

theorem order61 : Archive.compare cols GridMiddle.cols 61 21 = true := by decide +kernel

theorem order82 : Archive.compare cols GridMiddle.cols 82 36 = true := by decide +kernel

theorem order118 : Archive.compare cols GridMiddle.cols 118 30 = true := by decide +kernel

theorem order148 : Archive.compare cols GridMiddle.cols 148 58 = true := by decide +kernel

theorem order206 : Archive.compare cols GridMiddle.cols 206 54 = true := by decide +kernel

theorem order260 : Archive.compare cols GridMiddle.cols 260 52 = true := by decide +kernel

theorem order312 : Archive.compare cols GridMiddle.cols 312 57 = true := by decide +kernel

theorem order369 : Archive.compare cols GridMiddle.cols 369 68 = true := by decide +kernel

theorem order437 : Archive.compare cols GridMiddle.cols 437 86 = true := by decide +kernel

theorem order523 : Archive.compare cols GridMiddle.cols 523 79 = true := by decide +kernel

theorem order : Archive.compare cols GridMiddle.cols 0 602 = true :=
  (Archive.combine (Archive.combine (Archive.combine order0 (Archive.combine order12 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order37 order53 rfl rfl) (Archive.combine order61 order82 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order118 order148 rfl rfl) (Archive.combine order206 order260 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order312 order369 rfl rfl) (Archive.combine order437 order523 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = GridMiddle.t := by
  have p := Archive.palette (n := 1490) (k := 1109)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := GridMiddle.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout GridMiddle.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromGridMiddle
