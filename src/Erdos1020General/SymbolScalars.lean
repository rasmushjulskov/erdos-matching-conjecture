import Erdos1020General.SymbolOps

/-! Use one factor per draw in the falling-factorial ratios. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

def ratio (x y : Term Code.Field) : ℕ → Term Code.Field
  | 0 => .one
  | j+1 => .div (.mul (ratio x y j) (.sub x (.nat j))) (.sub y (.nat j))

def argument (a : Wire.Area) (z : Region) : Scalar → Term Code.Field
  | .prob p i n => ratio (rankSize i) (sampleSize p) n
  | v => formula a z v

theorem ratio_eq (s : Wire.Vars) (x y : Term Code.Field) (d : ℕ) :
    interpret s (ratio x y d) =
      Wire.falling (interpret s x) d / Wire.falling (interpret s y) d := by
  induction d with
  | zero =>
    change (1:ℝ) = 1/1
    norm_num
  | succ d ih =>
    change interpret s (ratio x y d) * (interpret s x - d) / (interpret s y - d) = _
    rw [ih,Wire.falling,Wire.falling,div_mul_eq_mul_div,div_div]
    ring

theorem argument_eq (s : Wire.Vars) (a : Wire.Area) (z : Region) (t : Scalar) :
    interpret s (argument a z t) = numeric s a z t := by
  cases t with
  | name k => exact formula_eq s a z (.name k)
  | rank i => exact formula_eq s a z (.rank i)
  | prob p i d => rw [argument,ratio_eq,sampleSize_eq]; rfl

def parameters (D : Bank) (a : Wire.Area) (z : Region) (t : Scalar) : Input :=
  Tape.fold (ops D (fun _ => tag 0))
    (fun i => some (Form.fixed (Frac.numOnly (P.variableAt i)))) (argument a z t)

def arithmetic (a : Wire.Area) (z : Region) :=
  ops Gate.bank (parameters Gate.bank a z)

theorem parameters_ok {s : Point} {D : Bank} (h : Stable D s)
    (a : Wire.Area) (z : Region) (f : Key → ℝ) (t : Scalar) :
    Holds s D f (parameters D a z t) (numeric s.toVars a z t) := by
  rw [← argument_eq]
  have zero : ∀ _i : Scalar, Holds s D f (tag 0) 0 :=
    fun _ => by simpa using Holds.tag_ok s D f 0
  have law := Holds.sound h f (args := fun _ => tag 0) (t := fun _ => 0) zero
  apply law.single
  intro i
  simp [Holds.some_iff]

theorem arithmetic_ok {s : Point} (h : Wire.Safe s.toVars)
    (a : Wire.Area) (z : Region) (f : Key → ℝ) :
    Tape.Sound (arithmetic a z) (Holds s Gate.bank f) (numeric s.toVars a z) f :=
  Holds.sound (Gate.stable h) f (parameters_ok (Gate.stable h) a z f)

#print axioms ratio_eq
#print axioms argument_eq
#print axioms parameters_ok
#print axioms arithmetic_ok
end Erdos1020.Symbolic
