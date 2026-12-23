import Erdos1020General.StampGridFarSaved
import Erdos1020General.StampGridFarBase

/-! Shared grid-far table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromGridFar
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 1399 (fun i => monomial (numerPow i)) numerRows divs GridFar.fetch

theorem coeff0 : every check 0 59 = true := by decide +kernel

theorem coeff59 : every check 59 5 = true := by decide +kernel

theorem coeff64 : every check 64 13 = true := by decide +kernel

theorem coeff77 : every check 77 13 = true := by decide +kernel

theorem coeff90 : every check 90 8 = true := by decide +kernel

theorem coeff98 : every check 98 27 = true := by decide +kernel

theorem coeff125 : every check 125 86 = true := by decide +kernel

theorem coeff211 : every check 211 86 = true := by decide +kernel

theorem coeff297 : every check 297 86 = true := by decide +kernel

theorem coeff383 : every check 383 55 = true := by decide +kernel

theorem coeff438 : every check 438 86 = true := by decide +kernel

theorem coeff524 : every check 524 86 = true := by decide +kernel

theorem coeff610 : every check 610 37 = true := by decide +kernel

theorem coeff647 : every check 647 45 = true := by decide +kernel

theorem coeff692 : every check 692 63 = true := by decide +kernel

theorem coeff755 : every check 755 36 = true := by decide +kernel

theorem coeff791 : every check 791 39 = true := by decide +kernel

theorem coeff830 : every check 830 44 = true := by decide +kernel

theorem coeff874 : every check 874 86 = true := by decide +kernel

theorem coeff960 : every check 960 44 = true := by decide +kernel

theorem coeff1004 : every check 1004 3 = true := by decide +kernel

theorem coeff1007 : every check 1007 7 = true := by decide +kernel

theorem coeff1014 : every check 1014 9 = true := by decide +kernel

theorem coeff1023 : every check 1023 4 = true := by decide +kernel

theorem coeff1027 : every check 1027 11 = true := by decide +kernel

theorem coeff1038 : every check 1038 5 = true := by decide +kernel

theorem coeff1043 : every check 1043 5 = true := by decide +kernel

theorem coeff1048 : every check 1048 6 = true := by decide +kernel

theorem coeff1054 : every check 1054 52 = true := by decide +kernel

theorem coeff : every check 0 1106 = true :=
  (together (together (together (together coeff0 (together coeff59 coeff64 rfl rfl) rfl rfl) (together (together coeff77 coeff90 rfl rfl) (together coeff98 coeff125 rfl rfl) rfl rfl) rfl rfl) (together (together coeff211 (together coeff297 coeff383 rfl rfl) rfl rfl) (together (together coeff438 coeff524 rfl rfl) (together coeff610 coeff647 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff692 (together coeff755 coeff791 rfl rfl) rfl rfl) (together (together coeff830 coeff874 rfl rfl) (together coeff960 coeff1004 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1007 coeff1014 rfl rfl) (together coeff1023 coeff1027 rfl rfl) rfl rfl) (together (together coeff1038 coeff1043 rfl rfl) (together coeff1048 coeff1054 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols GridFar.cols 0 12 = true := by decide +kernel

theorem order12 : Archive.compare cols GridFar.cols 12 13 = true := by decide +kernel

theorem order25 : Archive.compare cols GridFar.cols 25 12 = true := by decide +kernel

theorem order37 : Archive.compare cols GridFar.cols 37 16 = true := by decide +kernel

theorem order53 : Archive.compare cols GridFar.cols 53 8 = true := by decide +kernel

theorem order61 : Archive.compare cols GridFar.cols 61 21 = true := by decide +kernel

theorem order82 : Archive.compare cols GridFar.cols 82 36 = true := by decide +kernel

theorem order118 : Archive.compare cols GridFar.cols 118 30 = true := by decide +kernel

theorem order148 : Archive.compare cols GridFar.cols 148 58 = true := by decide +kernel

theorem order206 : Archive.compare cols GridFar.cols 206 54 = true := by decide +kernel

theorem order260 : Archive.compare cols GridFar.cols 260 52 = true := by decide +kernel

theorem order312 : Archive.compare cols GridFar.cols 312 57 = true := by decide +kernel

theorem order369 : Archive.compare cols GridFar.cols 369 68 = true := by decide +kernel

theorem order437 : Archive.compare cols GridFar.cols 437 86 = true := by decide +kernel

theorem order523 : Archive.compare cols GridFar.cols 523 79 = true := by decide +kernel

theorem order : Archive.compare cols GridFar.cols 0 602 = true :=
  (Archive.combine (Archive.combine (Archive.combine order0 (Archive.combine order12 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order37 order53 rfl rfl) (Archive.combine order61 order82 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order118 order148 rfl rfl) (Archive.combine order206 order260 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order312 order369 rfl rfl) (Archive.combine order437 order523 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = GridFar.t := by
  have p := Archive.palette (n := 1399) (k := 1106)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := GridFar.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout GridFar.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromGridFar
