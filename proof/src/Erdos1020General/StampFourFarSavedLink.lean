import Erdos1020General.StampFourFarSaved
import Erdos1020General.StampFourFarBase

/-! Shared four-far table in the literal format of the individual sign proofs. -/
namespace Erdos1020.Stamp.Archive.FromFourFar
open Symbolic Slice.SignWitness Slice.SignWitness.Replay
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def check := same 1399 (fun i => monomial (numerPow i)) numerRows divs FourFar.fetch

theorem coeff0 : every check 0 59 = true := by decide +kernel

theorem coeff59 : every check 59 5 = true := by decide +kernel

theorem coeff64 : every check 64 13 = true := by decide +kernel

theorem coeff77 : every check 77 13 = true := by decide +kernel

theorem coeff90 : every check 90 8 = true := by decide +kernel

theorem coeff98 : every check 98 20 = true := by decide +kernel

theorem coeff118 : every check 118 86 = true := by decide +kernel

theorem coeff204 : every check 204 86 = true := by decide +kernel

theorem coeff290 : every check 290 86 = true := by decide +kernel

theorem coeff376 : every check 376 56 = true := by decide +kernel

theorem coeff432 : every check 432 86 = true := by decide +kernel

theorem coeff518 : every check 518 86 = true := by decide +kernel

theorem coeff604 : every check 604 37 = true := by decide +kernel

theorem coeff641 : every check 641 45 = true := by decide +kernel

theorem coeff686 : every check 686 63 = true := by decide +kernel

theorem coeff749 : every check 749 36 = true := by decide +kernel

theorem coeff785 : every check 785 39 = true := by decide +kernel

theorem coeff824 : every check 824 44 = true := by decide +kernel

theorem coeff868 : every check 868 86 = true := by decide +kernel

theorem coeff954 : every check 954 44 = true := by decide +kernel

theorem coeff998 : every check 998 3 = true := by decide +kernel

theorem coeff1001 : every check 1001 7 = true := by decide +kernel

theorem coeff1008 : every check 1008 9 = true := by decide +kernel

theorem coeff1017 : every check 1017 4 = true := by decide +kernel

theorem coeff1021 : every check 1021 11 = true := by decide +kernel

theorem coeff1032 : every check 1032 5 = true := by decide +kernel

theorem coeff1037 : every check 1037 5 = true := by decide +kernel

theorem coeff1042 : every check 1042 6 = true := by decide +kernel

theorem coeff1048 : every check 1048 52 = true := by decide +kernel

theorem coeff : every check 0 1100 = true :=
  (together (together (together (together coeff0 (together coeff59 coeff64 rfl rfl) rfl rfl) (together (together coeff77 coeff90 rfl rfl) (together coeff98 coeff118 rfl rfl) rfl rfl) rfl rfl) (together (together coeff204 (together coeff290 coeff376 rfl rfl) rfl rfl) (together (together coeff432 coeff518 rfl rfl) (together coeff604 coeff641 rfl rfl) rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff686 (together coeff749 coeff785 rfl rfl) rfl rfl) (together (together coeff824 coeff868 rfl rfl) (together coeff954 coeff998 rfl rfl) rfl rfl) rfl rfl) (together (together (together coeff1001 coeff1008 rfl rfl) (together coeff1017 coeff1021 rfl rfl) rfl rfl) (together (together coeff1032 coeff1037 rfl rfl) (together coeff1042 coeff1048 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem order0 : Archive.compare cols FourFar.cols 0 12 = true := by decide +kernel

theorem order12 : Archive.compare cols FourFar.cols 12 13 = true := by decide +kernel

theorem order25 : Archive.compare cols FourFar.cols 25 12 = true := by decide +kernel

theorem order37 : Archive.compare cols FourFar.cols 37 23 = true := by decide +kernel

theorem order60 : Archive.compare cols FourFar.cols 60 10 = true := by decide +kernel

theorem order70 : Archive.compare cols FourFar.cols 70 21 = true := by decide +kernel

theorem order91 : Archive.compare cols FourFar.cols 91 43 = true := by decide +kernel

theorem order134 : Archive.compare cols FourFar.cols 134 45 = true := by decide +kernel

theorem order179 : Archive.compare cols FourFar.cols 179 50 = true := by decide +kernel

theorem order229 : Archive.compare cols FourFar.cols 229 51 = true := by decide +kernel

theorem order280 : Archive.compare cols FourFar.cols 280 51 = true := by decide +kernel

theorem order331 : Archive.compare cols FourFar.cols 331 55 = true := by decide +kernel

theorem order386 : Archive.compare cols FourFar.cols 386 62 = true := by decide +kernel

theorem order448 : Archive.compare cols FourFar.cols 448 86 = true := by decide +kernel

theorem order534 : Archive.compare cols FourFar.cols 534 68 = true := by decide +kernel

theorem order : Archive.compare cols FourFar.cols 0 602 = true :=
  (Archive.combine (Archive.combine (Archive.combine order0 (Archive.combine order12 order25 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order37 order60 rfl rfl) (Archive.combine order70 order91 rfl rfl) rfl rfl) rfl rfl) (Archive.combine (Archive.combine (Archive.combine order134 order179 rfl rfl) (Archive.combine order229 order280 rfl rfl) rfl rfl) (Archive.combine (Archive.combine order331 order386 rfl rfl) (Archive.combine order448 order534 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem link : layout = FourFar.t := by
  have p := Archive.palette (n := 1399) (k := 1100)
    (u := fun i => monomial (numerPow i)) (a := numerRows) (d := divs)
    (p := FourFar.fetch) coeff
  have c := Archive.columns order (by decide +kernel)
  unfold layout FourFar.t Print.layout numer
  rw [p,c]

#print axioms coeff
#print axioms order
#print axioms link
end Erdos1020.Stamp.Archive.FromFourFar
