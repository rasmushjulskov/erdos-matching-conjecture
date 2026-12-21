import Erdos1020General.CodeTerm
import Lean

/-! Submit only reflexivity. The kernel checks the entire definitional equality.
This avoids asking the elaborator to unfold the sampling recursion a second time. -/

namespace Erdos1020.Slice.Traces.Moments.Code
open Lean Meta Elab Tactic

elab "code_refl" : tactic => withMainContext do
  let m ← getMainGoal
  let t ← instantiateMVars (← m.getType)
  let some (_,a,_) := t.eq? | throwError "expected equality"
  m.assign (← mkEqRefl a)
  replaceMainGoal []

theorem numeral_test (k : ℕ) (s : Scalar → ℝ) (v : Moments.Key → ℝ) :
    value s v (.nat k) = k := by code_refl

#print axioms numeral_test
end Erdos1020.Slice.Traces.Moments.Code
