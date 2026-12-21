import Erdos1020General.MomentBulkBase
import Erdos1020General.MomentBulkWide
import Erdos1020General.MomentStarBase
import Erdos1020General.MomentStarWide

/-! The column vector and its exact integer majorant in each region and parameter range. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains

def marked : Region → Bool
  | .small | .medium | .large => true
  | _ => false

def width (z : Region) := if marked z then 1891 else 602

def order (k : ℕ) (z : Region) :=
  if k ≤ 4 then (if marked z then StarBase.columns else BulkBase.columns)
  else if marked z then StarWide.columns else BulkWide.columns

def fees (k r : ℕ) (z : Region) :=
  if k ≤ 4 then (if marked z then StarBase.fees0 else BulkBase.fees0)
  else if marked z then
    (if 25 ≤ k ∧ 24 ≤ r then StarWide.fees8 else StarWide.fees4)
  else match z with
    | .low => if 25 ≤ k ∧ 24 ≤ r then BulkWide.fees5 else BulkWide.fees1
    | .high => if 25 ≤ k ∧ 24 ≤ r then BulkWide.fees6 else BulkWide.fees2
    | .middle => if 25 ≤ k ∧ 24 ≤ r then BulkWide.fees7 else BulkWide.fees3
    | _ => BulkWide.fees4

theorem layouts (k : ℕ) (z : Region) : layout (order k z) (width z) = true := by
  unfold order width
  split_ifs
  · exact StarBase.shape
  · exact BulkBase.shape
  · exact StarWide.shape
  exact BulkWide.shape

set_option maxHeartbeats 1500000 in
theorem checked (k r : ℕ) (z : Region) :
    Covered k r z (width z) (order k z) (fees k r z) := by
  refine ⟨layouts k z,?_⟩
  by_cases hk : k ≤ 4
  · simp only [values,numberFor,order,fees,ite_eq_left hk]
    split
    · exact StarBase.bills0
    exact BulkBase.bills0
  cases z <;> by_cases big : 25 ≤ k ∧ 24 ≤ r <;>
    simp only [values,numberFor,order,fees,marked,hk,big,↓reduceIte,Bool.false_eq_true]
  · exact BulkWide.bills5
  · exact BulkWide.bills1
  · exact BulkWide.bills6
  · exact BulkWide.bills2
  · exact BulkWide.bills7
  · exact BulkWide.bills3
  · exact BulkWide.bills4
  · exact BulkWide.bills4
  · exact StarWide.bills8
  · exact StarWide.bills4
  · exact StarWide.bills8
  · exact StarWide.bills4
  · exact StarWide.bills8
  exact StarWide.bills4

def assignment (u : Setup n m r) (z : Region) (j : Fin (width z)) :=
  eval u (rowAt (order (m+1) z) j.val)

def majorant (k r : ℕ) (z : Region) (j : Fin (width z)) :=
  feeAt (fees k r z) j.val

theorem absolute {u : Setup n m r} {z : Region} (su : Meets u z) (j : Fin (width z)) :
    |assignment u z j| ≤ majorant (m+1) r z j :=
  (checked (m+1) r z).absolute su j.val j.isLt

def constIdx (z : Region) : Fin (width z) := ⟨0,by unfold width; split <;> decide⟩
def varIdx (z : Region) : Fin (width z) := ⟨4,by unfold width; split <;> decide⟩

theorem special (u : Setup n m r) (z : Region) :
    assignment u z (constIdx z) = 1 ∧ assignment u z (varIdx z) = variance r u.c :=
  (checked (m+1) r z).special

theorem separate (z : Region) : varIdx z ≠ constIdx z := by
  intro h
  have t := congrArg Fin.val h
  exact (by decide : (4:ℕ) ≠ 0) t

#print axioms checked
#print axioms absolute
#print axioms special
#print axioms separate
end Erdos1020.Slice.Traces.Moments
