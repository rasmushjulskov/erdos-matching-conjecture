import Erdos1020General.CodeLayout
import Erdos1020General.CodeSigns

/-! Reconstruct the numerical row program and certify its full substitution and ordering. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

/-- A parameter and the value assigned to each primitive determine every code. -/
def run (s : Wire.Vars) (a : Wire.Area) (z : Region) (f : Key → ℝ) :=
  value (numeric s a z) (Entry.atPoint s a z f)

def coordinate (m : ℕ) (z : Region) (f : Key → ℝ) (i : ℕ) :=
  ((rowAt (order (m+1) z) i).map f).prod

def bounds (m r : ℕ) (z : Region) (f : Key → ℝ) :=
  if m+1 ≤ 4 then [] else
    (priority (marked z)).flatMap fun i =>
      let q := feeAt (fees (m+1) r z) i
      [q - coordinate m z f i,q + coordinate m z f i]

/-- Code for the six equations, scalar inequalities and packed lower triangles. -/
def program (m r : ℕ) (z : Region) (f : Key → ℝ) :=
  let t := run (Wire.source m r) (Wire.area m r) z f
  eqRows.map t ++ baseRows.map t ++
    (if marked z then traceRows.map t else []) ++ bounds m r z f ++
    baseData.map t ++ (if marked z then traceData.map t else [])

theorem eval_eq (p : Wire.Space n m r) (v : Book n m r) :
    run (Wire.source m r) (Wire.area m r) z v.get = readEntry z v.reduced := by
  rw [run,readEntry,scalars p,entries p]

theorem bound_eq (v : Book n m r) :
    bounds m r z v.get = (v.margins z).scalars ∧ (v.margins z).blocks = [] := by
  rw [Book.margins,bounds]
  split <;> exact ⟨rfl,rfl⟩

theorem program_eq (p : Wire.Space n m r) (v : Book n m r) :
    program m r z v.get = v.reduced.rows z := by
  simp only [program]
  rw [eval_eq p v,eqRows_checked,baseRows_checked,traceRows_checked,baseData_checked,
      traceData_checked,(bound_eq (z := z) v).1,Book.rows,Book.panel,Panel.rows,margins_eq]
  have e := (bound_eq (z := z) v).2
  split <;> simp only [Panel.add,e,List.append_nil,pack_append,List.append_assoc]

open Certificate

/-- This predicate has no unreduced lookups or families. -/
def Matches (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ f : Key → ℝ, Align (readAt (scores a (fun i => coordinate m z f i.val))) 0
    (program m r z f)

theorem Matches.agreement {a : ArrayAt m z} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : Matches m r z a) : ArithmeticAgreement m r z a := by
  intro v
  have t := h v.get
  rw [program_eq (show Wire.Space ((m+1)*r-1) m r from ⟨hm,hr,rfl⟩) v] at t
  exact t

theorem Matches.numeric {a : ArrayAt m z} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : Matches m r z a) (d : SignData m r z a) : Numeric z (m+1) r :=
  ⟨a,h.agreement hm hr,⟨d⟩⟩

#print axioms eval_eq
#print axioms bound_eq
#print axioms program_eq
#print axioms Matches.agreement
#print axioms Matches.numeric
end Erdos1020.Slice.Traces.Moments.Code
