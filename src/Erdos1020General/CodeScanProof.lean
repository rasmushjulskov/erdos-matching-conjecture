import Erdos1020General.CodeScanTable

/-! Proof search for the support rules. Only the resulting applications of
Within and Scanned are used in a proof. Missing variables, products or
nonconstant denominators stop construction. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Scan
open Lean Meta Elab Tactic

structure State where
  index : Index
  times : Memo
  terms : IO.Ref (Std.HashMap Expr Result)

def start : MetaM State := do
  return ⟨← catalog,← IO.mkRef {},← IO.mkRef {}⟩

def unary (s : State) (K V : Expr) (n : Name) (a e : Expr) (x : Result) : MetaM Result := do
  if n == ``Code.Term.neg then
    return ⟨x.mask,app ``Within.neg #[num x.mask,K,table,V,a,x.proof]⟩
  let some d ← getNatValue? (← whnf e) | throwError "expected exponent at {e}"
  if x.mask == 1 then
    return ⟨1,app ``Within.pow #[K,table,V,a,x.proof,e]⟩
  let p ← merge s.index s.times 300 x.mask x.mask
  if d == 2 then
    return ⟨p.mask,app ``Within.square #[num p.mask,num x.mask,K,table,V,a,x.proof,p.proof]⟩
  unless d == 3 do throwError "unexpected variable power {d}"
  let q ← merge s.index s.times 300 p.mask x.mask
  return ⟨q.mask,app ``Within.cube
    #[num q.mask,num x.mask,num p.mask,K,table,V,a,x.proof,p.proof,q.proof]⟩

def binary (s : State) (K V : Expr) (n : Name) (a b : Expr) (l r : Result) : MetaM Result := do
  let args := #[K,table,V,a,b,l.proof,r.proof]
  let i := num l.mask
  let j := num r.mask
  if n == ``Code.Term.add || n == ``Code.Term.sub then
    let op := if n == ``Code.Term.add then ``Within.add else ``Within.sub
    return ⟨l.mask ||| r.mask,app op (#[i,j] ++ args)⟩
  if n == ``Code.Term.div then
    unless r.mask == 1 do throwError "variable denominator {b}"
    return ⟨l.mask,app ``Within.div (#[i] ++ args)⟩
  unless n == ``Code.Term.mul do throwError "unexpected binary operation {n}"
  if l.mask == 1 then return ⟨r.mask,app ``Within.lmul (#[j] ++ args)⟩
  if r.mask == 1 then return ⟨l.mask,app ``Within.rmul (#[i] ++ args)⟩
  let v ← merge s.index s.times 300 l.mask r.mask
  return ⟨v.mask,app ``Within.mul (#[num v.mask,i,j] ++ args ++ #[v.proof])⟩

def literal (s : State) (u : Expr) : MetaM Result := do
  let some n := u.constName? | throwError "expected named variable {u}"
  let some i := s.index.find[[n]]? | throwError "unknown coordinate {n}"
  let w ← mkListLit (mkConst ``Moments.Key) [u]
  return ⟨2^i,app ``Within.primitive #[num i,table,u,← mkEqRefl w]⟩

def walk (s : State) (fuel : Nat) (expr : Expr) : MetaM Result := do
  match fuel with
  | 0 => throwError "depth limit on row expansion"
  | d+1 =>
    if let some v := (← s.terms.get)[expr]? then return v
    let t ← whnf expr
    let some n := t.getAppFn.constName? | throwError "expected a constructor at {expr}"
    let args := t.getAppArgs
    let K := args[0]!
    let inner := K.isConstOf ``Moments.Key
    let V := mkConst (if inner then ``prim else ``outer)
    let mut result : Result := ⟨0,table⟩
    if n == ``Code.Term.atom then
      let u := args[1]!
      if inner then
        result ← literal s u
      else
        let e ← whnf u
        unless e.isAppOf ``Entry.mk do throwError "unknown lookup {u}"
        let l ← walk s d e.getAppArgs[1]!
        result := ⟨l.mask,app ``Within.lookup #[num l.mask,table,u,l.proof]⟩
    else if n == ``Code.Term.arg || n == ``Code.Term.nat then
      let h := if n == ``Code.Term.arg then ``Within.arg else ``Within.nat
      result := ⟨1,app h #[K,table,V,args[1]!]⟩
    else if n == ``Code.Term.zero || n == ``Code.Term.one then
      let h := if n == ``Code.Term.zero then ``Within.zero else ``Within.one
      result := ⟨1,app h #[K,table,V]⟩
    else
      let a := args[1]!
      let b := args.back!
      let l ← walk s d a
      if n == ``Code.Term.neg || n == ``Code.Term.pow then
        result ← unary s K V n a b l
      else
        result ← binary s K V n a b l (← walk s d b)
    s.terms.modify (·.insert expr result)
    return result

def rows (s : State) (b : Nat) (xs : Expr) : MetaM Expr := do
  let mut tail := xs
  let mut pieces := #[]
  for x in (← readList xs) do
    let r ← walk s 9000 x
    unless r.mask &&& b == r.mask do throwError "term out of range {x}"
    tail := (← whnf tail).getAppArgs[2]!
    let e ← mkEqRefl (num r.mask)
    pieces := pieces.push (app ``Scanned.cons #[table,num b,num r.mask,x,tail,r.proof,e])
  let mut h := app ``Scanned.nil #[table,num b]
  for part in pieces.reverse do h := mkApp part h
  return h

elab "scan_rows" : tactic => withMainContext do
  let m ← getMainGoal
  let t ← instantiateMVars (← m.getType)
  unless t.isAppOf ``Scanned do throwError "expected Scanned"
  let a := t.getAppArgs
  let b ← if a[1]!.isConstOf ``basicMask then pure (2^602-1)
    else if a[1]!.isConstOf ``markedMask then pure (2^1891-1)
    else throwError "expected a named mask"
  let s ← start
  m.assign (← rows s b a[2]!)
  replaceMainGoal []

#print axioms Scanned.cons
end Erdos1020.Slice.Traces.Moments.Code.Scan
