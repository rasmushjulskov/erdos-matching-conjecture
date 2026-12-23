import Erdos1020General.StampSaved
import Erdos1020General.StampGridBase

/-! Shared low table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.Low
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 1490 (fun i => monomial (numerPow i)) numerRows divs GridLow.fetch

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

theorem coeff367 : every check 367 55 = true := by decide +kernel

theorem coeff422 : every check 422 86 = true := by decide +kernel

theorem coeff508 : every check 508 86 = true := by decide +kernel

theorem coeff594 : every check 594 41 = true := by decide +kernel

theorem coeff635 : every check 635 46 = true := by decide +kernel

theorem coeff681 : every check 681 64 = true := by decide +kernel

theorem coeff745 : every check 745 42 = true := by decide +kernel

theorem coeff787 : every check 787 33 = true := by decide +kernel

theorem coeff820 : every check 820 40 = true := by decide +kernel

theorem coeff860 : every check 860 86 = true := by decide +kernel

theorem coeff946 : every check 946 59 = true := by decide +kernel

theorem coeff1005 : every check 1005 12 = true := by decide +kernel

theorem coeff1017 : every check 1017 5 = true := by decide +kernel

theorem coeff1022 : every check 1022 2 = true := by decide +kernel

theorem coeff1024 : every check 1024 2 = true := by decide +kernel

theorem coeff1026 : every check 1026 4 = true := by decide +kernel

theorem coeff1030 : every check 1030 7 = true := by decide +kernel

theorem coeff1037 : every check 1037 4 = true := by decide +kernel

theorem coeff1041 : every check 1041 2 = true := by decide +kernel

theorem coeff1043 : every check 1043 4 = true := by decide +kernel

theorem coeff1047 : every check 1047 5 = true := by decide +kernel

theorem coeff1052 : every check 1052 37 = true := by decide +kernel

theorem coeff1089 : every check 1089 16 = true := by decide +kernel

theorem coeff : every check 0 1105 = true :=
  (together (together (together (together (together coeff0 coeff63 rfl rfl) (together coeff75 coeff79 rfl rfl) rfl rfl) (together (together coeff81 coeff92 rfl rfl) (together coeff98 coeff109 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff195 coeff281 rfl rfl) (together coeff367 coeff422 rfl rfl) rfl rfl) (together (together coeff508 coeff594 rfl rfl) (together coeff635 coeff681 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff745 coeff787 rfl rfl) (together coeff820 coeff860 rfl rfl) rfl rfl) (together (together coeff946 coeff1005 rfl rfl) (together coeff1017 coeff1022 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1024 coeff1026 rfl rfl) (together coeff1030 coeff1037 rfl rfl) rfl rfl) (together (together coeff1041 coeff1043 rfl rfl) (together coeff1047 (together coeff1052 coeff1089 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols GridLow.cols 0 12 = true := by decide +kernel

theorem order12 : Archive.compare cols GridLow.cols 12 13 = true := by decide +kernel

theorem order25 : Archive.compare cols GridLow.cols 25 12 = true := by decide +kernel

theorem order37 : Archive.compare cols GridLow.cols 37 16 = true := by decide +kernel

theorem order53 : Archive.compare cols GridLow.cols 53 8 = true := by decide +kernel

theorem order61 : Archive.compare cols GridLow.cols 61 21 = true := by decide +kernel

theorem order82 : Archive.compare cols GridLow.cols 82 36 = true := by decide +kernel

theorem order118 : Archive.compare cols GridLow.cols 118 30 = true := by decide +kernel

theorem order148 : Archive.compare cols GridLow.cols 148 58 = true := by decide +kernel

theorem order206 : Archive.compare cols GridLow.cols 206 54 = true := by decide +kernel

theorem order260 : Archive.compare cols GridLow.cols 260 52 = true := by decide +kernel

theorem order312 : Archive.compare cols GridLow.cols 312 57 = true := by decide +kernel

theorem order369 : Archive.compare cols GridLow.cols 369 68 = true := by decide +kernel

theorem order437 : Archive.compare cols GridLow.cols 437 86 = true := by decide +kernel

theorem order523 : Archive.compare cols GridLow.cols 523 79 = true := by decide +kernel

theorem order : Archive.compare cols GridLow.cols 0 602 = true :=
  (Archive.combine (Archive.combine (Archive.combine order0 (Archive.combine order12 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order37 order53 rfl rfl) (Archive.combine order61 order82 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order118 order148 rfl rfl) (Archive.combine order206 order260 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order312 order369 rfl rfl) (Archive.combine order437 order523 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = GridLow.t := by
  have p := Archive.palette (n := 1490) (k := 1105)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := GridLow.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout GridLow.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.Low
