import Erdos1020General.StampScope

/-! No unmarked equation or matrix entry uses the exterior cutoff.
This matters because that cutoff changes between the two strips. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Slice.Traces.Moments.Code.Tape (unroll)

def independent : Term Key → Bool
  | .arg (.name .awayMin) => false
  | .add a b | .sub a b | .mul a b | .div a b => independent a && independent b
  | .neg a | .pow a _ => independent a
  | _ => true

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

theorem eq_only : eqRows.all (fun e => independent (unroll e)) = true := by decide +kernel
theorem rows_only : baseRows.all (fun e => independent (unroll e)) = true := by decide +kernel
theorem data_only : baseData.all (fun e => independent (unroll e)) = true := by decide +kernel

theorem same_number (s : Wire.Vars) {a : Wire.Area} (e : a = .x ∨ a = .y)
    {t : Scalar} (h : independent (.arg t) = true) :
    numeric s .grid .low t = numeric s a .low t := by
  rw [← formula_eq,← formula_eq]
  rcases e with rfl|rfl <;> cases t with
  | name k => cases k <;> first | rfl | contradiction
  | rank => rfl
  | prob => rfl

theorem same_value (s : Wire.Vars) {a : Wire.Area} (e : a = .x ∨ a = .y)
    (f : Key → ℝ) {v : Term Key} (h : independent v = true) :
    value (numeric s .grid .low) f v = value (numeric s a .low) f v := by
  induction v with
  | arg => exact same_number s e h
  | _ => simp only [independent,Bool.and_eq_true] at h <;> simp_all only [value]

theorem same_group (s : Wire.Vars) {a : Wire.Area} (e : a = .x ∨ a = .y)
    (f : Key → ℝ) {l : List (Term Entry)} (h : l.all (fun u => independent (unroll u)) = true) :
    l.map (Code.run s .grid .low f) = l.map (Code.run s a .low f) := by
  apply List.map_congr_left
  intro t ht
  rw [← Tape.unroll_eq,← Tape.unroll_eq]
  exact same_value s e f (List.all_eq_true.mp h _ ht)

#print axioms eq_only
#print axioms rows_only
#print axioms data_only
#print axioms same_group
end Erdos1020.Stamp
