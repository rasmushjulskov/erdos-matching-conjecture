import Erdos1020General.DyadStatement
import Lean

/-!
Compare the exact problem type and its three definitions to an
independently loaded formal-conjectures module. The current environment
receives only the three definitions and the proposition extracted from
the theorem type. Each renamed declaration is checked by the kernel.
-/

open Lean Meta Elab Command

namespace FC9097Link

def renamed : List (Name × Name) :=
  [(`Finset.HasHypergraphMatching, `FC9097.Finset.HasHypergraphMatching),
   (`Hypergraph.extremalNumber, `FC9097.Hypergraph.extremalNumber),
   (`Erdos1020.f, `FC9097.Erdos1020.f)]

def ren (n : Name) : Name := (renamed.lookup n).getD n

def renExpr (e : Expr) : Expr :=
  e.replace fun
    | .const n us => if (renamed.lookup n).isSome then some (.const (ren n) us) else none
    | _ => none

def upstreamModule : Name := `FormalConjectures.ErdosProblems.«1020»

/-- Copies the upstream declarations into the current environment (kernel-checked). Also checks
that every OTHER constant they mention is from the same module with identical type and body in both environments. -/
def importUpstream : CoreM Unit := do
  let envUp ← importModules #[{ module := upstreamModule }] {} (loadExts := false)
  let env ← getEnv
  let some (.thmInfo stmt) := envUp.find? `Erdos1020.erdos_1020
    | throwError "upstream erdos_1020 not found"
  -- foreign-constant check over the bodies/types we copy
  let mut used : NameSet := {}
  for (n, _) in renamed do
    let some ci := envUp.find? n | throwError "upstream {n} not found"
    used := ci.type.getUsedConstants.foldl (·.insert ·) used
    used := (ci.value?.getD (.sort 0)).getUsedConstants.foldl (·.insert ·) used
  used := stmt.type.getUsedConstants.foldl (·.insert ·) used
  for c in used.toList do
    if (renamed.lookup c).isSome then continue
    let some a := envUp.find? c | throwError "?? {c}"
    let some b := env.find? c | throwError "constant {c} used upstream is missing in our environment"
    unless a.type.equal b.type && (a.value?.map (·.equal (b.value?.getD (.sort 0)))).getD true do
      throwError "constant {c} differs between environments"
    let modUp := (envUp.getModuleIdxFor? c).map (envUp.header.moduleNames[·]!)
    let modUs := (env.getModuleIdxFor? c).map (env.header.moduleNames[·]!)
    unless modUp == modUs do throwError "constant {c}: module {modUp} vs {modUs}"
  IO.println s!"Shared external constants {used.size - 3} (each identical, same module, in both environments)"
  for (n, n') in renamed do
    let some (.defnInfo d) := envUp.find? n | throwError "upstream {n} is not a definition"
    let mod := (envUp.getModuleIdxFor? n).map (envUp.header.moduleNames[·]!)
    IO.println s!"copying {n} (from {mod}) as {n'}"
    addDecl (.defnDecl { d with name := n', type := renExpr d.type, value := renExpr d.value,
                                 all := d.all.map ren })
  addDecl (.defnDecl { name := `FC9097.Erdos1020.erdos_1020_statement, levelParams := stmt.levelParams,
                       type := .sort 0, value := renExpr stmt.type, hints := .abbrev, safety := .safe })
  IO.println "Read upstream Erdos1020.erdos_1020 type"

end FC9097Link

run_cmd liftCoreM FC9097Link.importUpstream

/-! ## The definitional link (kernel `rfl`) -/

theorem FC9097.Finset.HasHypergraphMatching_eq.{u} :
    @FC9097.Finset.HasHypergraphMatching.{u} = @Finset.HasHypergraphMatching.{u} := rfl

theorem FC9097.Hypergraph.extremalNumber_eq :
    FC9097.Hypergraph.extremalNumber = Hypergraph.extremalNumber := rfl

theorem FC9097.Erdos1020.f_eq : FC9097.Erdos1020.f = Erdos1020.f := rfl

theorem FC9097.problem_eq :
    FC9097.Erdos1020.erdos_1020_statement = Erdos1020.Problem := rfl

theorem FC9097.confirm {w : Erdos1020.Domains.Region → Erdos1020.Dyad.Spot → ByteArray}
    (ok : Erdos1020.Dyad.verify w = true) :
    FC9097.Erdos1020.erdos_1020_statement :=
  Erdos1020.Dyad.problem ok

#print axioms FC9097.Finset.HasHypergraphMatching_eq
#print axioms FC9097.Hypergraph.extremalNumber_eq
#print axioms FC9097.Erdos1020.f_eq
#print axioms FC9097.problem_eq
#print axioms FC9097.confirm
