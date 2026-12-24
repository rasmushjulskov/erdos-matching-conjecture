import Erdos1020General.StampCornerMiddleSaved
import Erdos1020General.StampCornerMiddleBase

/-! Shared corner-middle table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromCornerMiddle
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 1490 (fun i => monomial (numerPow i)) numerRows divs CornerMiddle.fetch

theorem coeff0 : every check 0 59 = true := by decide +kernel

theorem coeff59 : every check 59 5 = true := by decide +kernel

theorem coeff64 : every check 64 11 = true := by decide +kernel

theorem coeff75 : every check 75 4 = true := by decide +kernel

theorem coeff79 : every check 79 2 = true := by decide +kernel

theorem coeff81 : every check 81 9 = true := by decide +kernel

theorem coeff90 : every check 90 6 = true := by decide +kernel

theorem coeff96 : every check 96 5 = true := by decide +kernel

theorem coeff101 : every check 101 59 = true := by decide +kernel

theorem coeff160 : every check 160 86 = true := by decide +kernel

theorem coeff246 : every check 246 75 = true := by decide +kernel

theorem coeff321 : every check 321 73 = true := by decide +kernel

theorem coeff394 : every check 394 54 = true := by decide +kernel

theorem coeff448 : every check 448 86 = true := by decide +kernel

theorem coeff534 : every check 534 82 = true := by decide +kernel

theorem coeff616 : every check 616 39 = true := by decide +kernel

theorem coeff655 : every check 655 51 = true := by decide +kernel

theorem coeff706 : every check 706 70 = true := by decide +kernel

theorem coeff776 : every check 776 28 = true := by decide +kernel

theorem coeff804 : every check 804 41 = true := by decide +kernel

theorem coeff845 : every check 845 53 = true := by decide +kernel

theorem coeff898 : every check 898 86 = true := by decide +kernel

theorem coeff984 : every check 984 22 = true := by decide +kernel

theorem coeff1006 : every check 1006 5 = true := by decide +kernel

theorem coeff1011 : every check 1011 8 = true := by decide +kernel

theorem coeff1019 : every check 1019 4 = true := by decide +kernel

theorem coeff1023 : every check 1023 2 = true := by decide +kernel

theorem coeff1025 : every check 1025 2 = true := by decide +kernel

theorem coeff1027 : every check 1027 4 = true := by decide +kernel

theorem coeff1031 : every check 1031 7 = true := by decide +kernel

theorem coeff1038 : every check 1038 4 = true := by decide +kernel

theorem coeff1042 : every check 1042 2 = true := by decide +kernel

theorem coeff1044 : every check 1044 2 = true := by decide +kernel

theorem coeff1046 : every check 1046 5 = true := by decide +kernel

theorem coeff1051 : every check 1051 19 = true := by decide +kernel

theorem coeff1070 : every check 1070 36 = true := by decide +kernel

theorem coeff : every check 0 1106 = true :=
  (together (together (together (together (together coeff0 coeff59 rfl rfl) (together coeff64 coeff75 rfl rfl) rfl rfl) (together (together coeff79 coeff81 rfl rfl) (together coeff90 (together coeff96 coeff101 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff160 coeff246 rfl rfl) (together coeff321 coeff394 rfl rfl) rfl rfl) (together (together coeff448 coeff534 rfl rfl) (together coeff616 (together coeff655 coeff706 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff776 coeff804 rfl rfl) (together coeff845 coeff898 rfl rfl) rfl rfl) (together (together coeff984 coeff1006 rfl rfl) (together coeff1011 (together coeff1019 coeff1023 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1025 coeff1027 rfl rfl) (together coeff1031 coeff1038 rfl rfl) rfl rfl) (together (together coeff1042 coeff1044 rfl rfl) (together coeff1046 (together coeff1051 coeff1070 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols CornerMiddle.cols 0 12 = true := by decide +kernel

theorem order12 : Archive.compare cols CornerMiddle.cols 12 13 = true := by decide +kernel

theorem order25 : Archive.compare cols CornerMiddle.cols 25 12 = true := by decide +kernel

theorem order37 : Archive.compare cols CornerMiddle.cols 37 16 = true := by decide +kernel

theorem order53 : Archive.compare cols CornerMiddle.cols 53 8 = true := by decide +kernel

theorem order61 : Archive.compare cols CornerMiddle.cols 61 21 = true := by decide +kernel

theorem order82 : Archive.compare cols CornerMiddle.cols 82 36 = true := by decide +kernel

theorem order118 : Archive.compare cols CornerMiddle.cols 118 30 = true := by decide +kernel

theorem order148 : Archive.compare cols CornerMiddle.cols 148 58 = true := by decide +kernel

theorem order206 : Archive.compare cols CornerMiddle.cols 206 54 = true := by decide +kernel

theorem order260 : Archive.compare cols CornerMiddle.cols 260 52 = true := by decide +kernel

theorem order312 : Archive.compare cols CornerMiddle.cols 312 57 = true := by decide +kernel

theorem order369 : Archive.compare cols CornerMiddle.cols 369 68 = true := by decide +kernel

theorem order437 : Archive.compare cols CornerMiddle.cols 437 86 = true := by decide +kernel

theorem order523 : Archive.compare cols CornerMiddle.cols 523 79 = true := by decide +kernel

theorem order : Archive.compare cols CornerMiddle.cols 0 602 = true :=
  (Archive.combine (Archive.combine (Archive.combine order0 (Archive.combine order12 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order37 order53 rfl rfl) (Archive.combine order61 order82 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order118 order148 rfl rfl) (Archive.combine order206 order260 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order312 order369 rfl rfl) (Archive.combine order437 order523 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = CornerMiddle.t := by
  have p := Archive.palette (n := 1490) (k := 1106)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := CornerMiddle.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout CornerMiddle.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromCornerMiddle
