import Erdos1020General.StampReuse

/-! The first 16 entries and 2,028 entries of the base lower triangles
are unchanged when passing from low to any of the marked regions.
Their column numbers and the intervening rows can change. -/

namespace Erdos1020.Stamp.Common
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Tape (unroll)
variable {a : Wire.Area} {z : Region} {s : Point}

def sameScalar : Scalar → Bool
  | .name .vLo | .name .vHi | .name .baseRate | .name .highRate | .name .piMin
  | .name .awayMin | .name .amplitude => false
  | _ => true

def permitted : Term Key → Bool
  | .arg k => sameScalar k
  | .add a b | .sub a b | .mul a b | .div a b => permitted a && permitted b
  | .neg a | .pow a _ => permitted a
  | _ => true

def neutral (l : List (Term Entry)) := l.all fun t => permitted (unroll t)

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

theorem prefix_ok : neutral (eqRows ++ Code.baseRows) = true := by decide +kernel
theorem core_ok : neutral (baseData.take 2028) = true := by decide +kernel
theorem prefix_len : (eqRows ++ Code.baseRows).length = 16 := by decide +kernel
theorem middle_len : traceRows.length = 218 := by decide +kernel
theorem base_len : baseData.length = 2046 := by decide +kernel
theorem trace_len : traceData.length = 3139 := by decide +kernel

theorem fixed_number (s : Wire.Vars) (a : Wire.Area) {t : Scalar} (h : sameScalar t = true)
    (hz : marked z = true) : numeric s .grid .low t = numeric s a z t := by
  rw [← formula_eq,← formula_eq]
  cases z <;> first | contradiction | skip
  all_goals
    cases t with
    | name k => cases k <;> first | rfl | contradiction
    | rank => rfl
    | prob => rfl

theorem fixed_value (s : Wire.Vars) (a : Wire.Area) (hz : marked z = true)
    (f : Key → ℝ) {v : Term Key} (h : permitted v = true) :
    value (numeric s .grid .low) f v = value (numeric s a z) f v := by
  induction v with
  | arg => exact fixed_number s a h hz
  | _ => simp only [permitted,Bool.and_eq_true] at h <;> simp_all only [value]

theorem fixed_group (s : Wire.Vars) (a : Wire.Area) (hz : marked z = true)
    (f : Key → ℝ) {l : List (Term Entry)} (h : neutral l = true) :
    l.map (Code.run s .grid .low f) = l.map (Code.run s a z f) := by
  apply List.map_congr_left
  intro t ht
  rw [← Tape.unroll_eq,← Tape.unroll_eq]
  exact fixed_value s a hz f (List.all_eq_true.mp h _ ht)

#print axioms prefix_ok
#print axioms core_ok
#print axioms fixed_group
end Erdos1020.Stamp.Common
