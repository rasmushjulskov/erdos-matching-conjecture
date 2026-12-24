import Erdos1020General.StampCornerLowSaved
import Erdos1020General.StampCornerLowBase

/-! Shared corner-low table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromCornerLow
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 1490 (fun i => monomial (numerPow i)) numerRows divs CornerLow.fetch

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

theorem coeff367 : every check 367 59 = true := by decide +kernel

theorem coeff426 : every check 426 86 = true := by decide +kernel

theorem coeff512 : every check 512 86 = true := by decide +kernel

theorem coeff598 : every check 598 38 = true := by decide +kernel

theorem coeff636 : every check 636 47 = true := by decide +kernel

theorem coeff683 : every check 683 60 = true := by decide +kernel

theorem coeff743 : every check 743 41 = true := by decide +kernel

theorem coeff784 : every check 784 33 = true := by decide +kernel

theorem coeff817 : every check 817 40 = true := by decide +kernel

theorem coeff857 : every check 857 86 = true := by decide +kernel

theorem coeff943 : every check 943 59 = true := by decide +kernel

theorem coeff1002 : every check 1002 12 = true := by decide +kernel

theorem coeff1014 : every check 1014 5 = true := by decide +kernel

theorem coeff1019 : every check 1019 2 = true := by decide +kernel

theorem coeff1021 : every check 1021 2 = true := by decide +kernel

theorem coeff1023 : every check 1023 4 = true := by decide +kernel

theorem coeff1027 : every check 1027 7 = true := by decide +kernel

theorem coeff1034 : every check 1034 4 = true := by decide +kernel

theorem coeff1038 : every check 1038 2 = true := by decide +kernel

theorem coeff1040 : every check 1040 4 = true := by decide +kernel

theorem coeff1044 : every check 1044 5 = true := by decide +kernel

theorem coeff1049 : every check 1049 37 = true := by decide +kernel

theorem coeff1086 : every check 1086 16 = true := by decide +kernel

theorem coeff : every check 0 1102 = true :=
  (together (together (together (together (together coeff0 coeff63 rfl rfl) (together coeff75 coeff79 rfl rfl) rfl rfl) (together (together coeff81 coeff92 rfl rfl) (together coeff98 coeff109 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff195 coeff281 rfl rfl) (together coeff367 coeff426 rfl rfl) rfl rfl) (together (together coeff512 coeff598 rfl rfl) (together coeff636 coeff683 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together (together coeff743 coeff784 rfl rfl) (together coeff817 coeff857 rfl rfl) rfl rfl) (together (together coeff943 coeff1002 rfl rfl) (together coeff1014 coeff1019 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1021 coeff1023 rfl rfl) (together coeff1027 coeff1034 rfl rfl) rfl rfl) (together (together coeff1038 coeff1040 rfl rfl) (together coeff1044 (together coeff1049 coeff1086 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols CornerLow.cols 0 12 = true := by decide +kernel

theorem order12 : Archive.compare cols CornerLow.cols 12 13 = true := by decide +kernel

theorem order25 : Archive.compare cols CornerLow.cols 25 12 = true := by decide +kernel

theorem order37 : Archive.compare cols CornerLow.cols 37 16 = true := by decide +kernel

theorem order53 : Archive.compare cols CornerLow.cols 53 8 = true := by decide +kernel

theorem order61 : Archive.compare cols CornerLow.cols 61 21 = true := by decide +kernel

theorem order82 : Archive.compare cols CornerLow.cols 82 36 = true := by decide +kernel

theorem order118 : Archive.compare cols CornerLow.cols 118 30 = true := by decide +kernel

theorem order148 : Archive.compare cols CornerLow.cols 148 58 = true := by decide +kernel

theorem order206 : Archive.compare cols CornerLow.cols 206 54 = true := by decide +kernel

theorem order260 : Archive.compare cols CornerLow.cols 260 52 = true := by decide +kernel

theorem order312 : Archive.compare cols CornerLow.cols 312 57 = true := by decide +kernel

theorem order369 : Archive.compare cols CornerLow.cols 369 68 = true := by decide +kernel

theorem order437 : Archive.compare cols CornerLow.cols 437 86 = true := by decide +kernel

theorem order523 : Archive.compare cols CornerLow.cols 523 79 = true := by decide +kernel

theorem order : Archive.compare cols CornerLow.cols 0 602 = true :=
  (Archive.combine (Archive.combine (Archive.combine order0 (Archive.combine order12 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order37 order53 rfl rfl) (Archive.combine order61 order82 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order118 order148 rfl rfl) (Archive.combine order206 order260 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order312 order369 rfl rfl) (Archive.combine order437 order523 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = CornerLow.t := by
  have p := Archive.palette (n := 1490) (k := 1102)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := CornerLow.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout CornerLow.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromCornerLow
