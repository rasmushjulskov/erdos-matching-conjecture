import Lean

/- Compare two *uninstalled* module groups with Lean's own deserializer.
   Server/private parts may refer to predecessors in their own group. All
   expression comparisons include binder names and annotations. No rewriting,
   type inference, proof irrelevance or name-based assumption is used. -/
open Lean

private def sameQuot : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

private def sameInd (a b : InductiveVal) : Bool :=
  a.numParams == b.numParams && a.numIndices == b.numIndices &&
  a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
  a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive

private def payload : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b =>
    a.all == b.all && a.hints == b.hints && a.safety == b.safety && a.value.equal b.value
  | .thmInfo a, .thmInfo b => a.all == b.all && a.value.equal b.value
  | .opaqueInfo a, .opaqueInfo b =>
    a.all == b.all && a.isUnsafe == b.isUnsafe && a.value.equal b.value
  | .quotInfo a, .quotInfo b => sameQuot a.kind b.kind
  | .inductInfo a, .inductInfo b => sameInd a b
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b =>
    a == b && (a.rules.zip b.rules).all fun (r, s) => r.rhs.equal s.rhs
  | _, _ => false

private def comparePart (x y : ModuleData) : IO Unit := do
  unless x.isModule == y.isModule && x.imports == y.imports &&
      x.constNames == y.constNames && x.constants.size == y.constants.size do
    throw <| IO.userError "different declaration names, imports or module flag"
  for a in x.constants, b in y.constants do
    unless a.name == b.name && a.levelParams == b.levelParams && a.type.equal b.type &&
        payload a b do
      throw <| IO.userError s!"different declaration: {a.name}, {b.name}"

private def parts (xs : Array String) : IO (Array (ModuleData × CompactedRegion)) := do
  if xs.isEmpty || xs.size > 3 then throw <| IO.userError "bad object group"
  readModuleDataParts (xs.map System.FilePath.mk)

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected comparison file"
  for line in ← IO.FS.lines file do
    let pair : Array (Array String) ← IO.ofExcept (Json.parse line >>= fromJson?)
    unless pair.size == 2 do throw <| IO.userError "expected a pair"
    let x ← parts pair[0]!
    let y ← parts pair[1]!
    unless x.size == y.size do throw <| IO.userError "different object group sizes"
    for a in x, b in y do comparePart a.1 b.1
    let some (header, _) := x[0]? | throw <| IO.userError "missing header"
    let project := header.imports.map (·.module) |>.filter fun m =>
      m.getRoot == `EMC || m.getRoot == `Erdos1020General
    IO.println (toJson (x.map (·.1.constants.size), project.map toString)).compress
