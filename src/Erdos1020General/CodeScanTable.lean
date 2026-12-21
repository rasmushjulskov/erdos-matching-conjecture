import Erdos1020General.CodeShelf
import Lean

/-! Construct proofs of product closure. The kernel checks the permutation of
each proposed product and the exact unions of its input and output masks. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Scan
open Lean Meta

structure Index where
  cols : Array (List Name)
  find : Std.HashMap (List Name) Nat

def readList (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut t ← whnf e
  for _ in [:6000] do
    if t.isAppOf ``List.nil then return out
    unless t.isAppOf ``List.cons do throwError "expected list {t}"
    out := out.push t.getAppArgs[1]!
    t ← whnf t.getAppArgs[2]!
  throwError "list exceeded inspection limit"

def catalog : MetaM Index := do
  let mut cols := #[]
  let mut find := {}
  for block in (← readList (mkConst ``shelf)) do
    for word in (← readList block) do
      let mut names := []
      for k in (← readList word) do
        let some n := k.constName? | throwError "expected a named variable {k}"
        names := n :: names
      let t := names.mergeSort Name.lt
      find := Std.HashMap.insert find t cols.size
      cols := cols.push t
  return ⟨cols,find⟩

def num (i : Nat) := mkRawNatLit i
def table := mkConst ``standard
def app (n : Name) (xs : Array Expr) := mkAppN (mkConst n) xs

structure Result where
  mask : Nat
  proof : Expr

abbrev Memo := IO.Ref (Std.HashMap (Nat × Nat) Result)

def mergeOne (s : Index) (i j : Nat) : MetaM Result := do
  let t := (s.cols[i]! ++ s.cols[j]!).mergeSort Name.lt
  let some k := s.find[t]? | throwError "missing product of {i} and {j}"
  let p ← mkEqRefl (mkConst ``Bool.true)
  return ⟨2^k,app ``Basis.merge #[table,num i,num j,num k,p]⟩

def merge (s : Index) (cache : Memo) (fuel a b : Nat) : MetaM Result := do
  match fuel with
  | 0 => throwError "too many factors"
  | d+1 =>
    if let some v := (← cache.get)[(a,b)]? then return v
    let mut term : Result := ⟨0,table⟩
    if a == 1 then
      term := ⟨b,app ``Basis.Times.unit #[table,num b]⟩
    else if b == 1 then
      let q := app ``Basis.Times.unit #[table,num a]
      term := ⟨a,app ``Basis.Times.flip #[table,num 1,num a,num a,q]⟩
    else
      let i := a.log2
      let j := b.log2
      let x := 2^i
      let y := 2^j
      if x < a then
        let l ← merge s cache d x b
        let r ← merge s cache d (a-x) b
        term := ⟨l.mask ||| r.mask,app ``Basis.Times.left
          #[table,num x,num (a-x),num l.mask,num r.mask,num b,l.proof,r.proof]⟩
      else if y < b then
        let l ← merge s cache d a y
        let r ← merge s cache d a (b-y)
        term := ⟨l.mask ||| r.mask,app ``Basis.Times.right
          #[table,num y,num (b-y),num l.mask,num r.mask,num a,l.proof,r.proof]⟩
      else
        term ← mergeOne s i j
    cache.modify (·.insert (a,b) term)
    return term

#print axioms Basis.merge
end Erdos1020.Slice.Traces.Moments.Code.Scan
