import Erdos1020General.CodeRows24

/-! Match the equation and scalar lists, and distribute lower triangles over joins. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def readEntry {n m r : ℕ} (z : Region) (v : Book n m r) :=
  value (original n m r z) (Entry.actual v)

theorem pack_append (l g : List Sheet) : package (l++g) = package l ++ package g := by
  induction l with
  | nil => simp [package]
  | cons a l ih => simp only [List.cons_append,package,ih,List.append_assoc]

theorem eqRows_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    eqRows.map (readEntry z v) = v.splice.equalities := by code_refl

#print axioms eqRows_checked
theorem baseRows_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    baseRows.map (readEntry z v) = (v.splice.core z).scalars := by code_refl

#print axioms baseRows_checked
theorem traceRows_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    traceRows.map (readEntry z v) = (v.splice.markedPanel z).scalars := by code_refl

#print axioms traceRows_checked
end Erdos1020.Slice.Traces.Moments.Code
