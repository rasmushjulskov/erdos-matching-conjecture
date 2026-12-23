import Erdos1020General.FastFinish
import Erdos1020General.PocketShort

/-! Remove the full low system at (5,3) from the list of separate computations. -/

namespace Erdos1020.Pocket

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
set_option Elab.async false
open Dyad EMC EMC.Spec
namespace Shorter
noncomputable section

def pick : Region → Spot → Bool
  | .low,.fixed m r => decide (m = 4 ∧ r = 3)
  | _,_ => false

theorem pick_eq {p : Spot} : pick z p = true ↔ z = .low ∧ p = .fixed 4 3 := by
  cases z <;> cases p <;> simp [pick]

theorem low53 : Done .low (.fixed 4 3) := by
  apply done_of_numeric
  intro m r _ _ e
  obtain ⟨rfl,rfl⟩ := e
  exact Fast.K5.excluded

def rest (z : Region) := (needed z).filter (fun p => !(pick z p))

theorem count_low : (rest .low).length = 1230 := by decide +kernel

theorem rest_eq (h : z ≠ .low) : rest z = needed z := by
  cases z <;> simp_all [rest,pick]

theorem count : (zones.flatMap rest).length = 6046 := by
  simp only [zones,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    count_low,rest_eq (z := .middle) (by simp),rest_eq (z := .far) (by simp),
    rest_eq (z := .small) (by simp),rest_eq (z := .medium) (by simp),
    rest_eq (z := .large) (by simp),middle_count,far_count,small_count,medium_count,
    large_count]

def Test := ∀ z, z ≠ Region.high → ∀ p ∈ rest z, Done z p

theorem Test.complete (h : Test) : Remaining := by
  intro z hz p hp
  by_cases q : z = .low ∧ p = .fixed 4 3
  · obtain ⟨rfl,rfl⟩ := q
    exact low53
  have e : pick z p = false := by
    cases t : pick z p with
    | false => rfl
    | true => exact (q (pick_eq.mp t)).elim
  exact h z hz p (List.mem_filter.mpr ⟨hp,by simp [e]⟩)

theorem erdos_1020 (h : Test) (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    EMCStatement r k :=
  h.complete.analytic.matching r k hr hk

theorem equality (h : Test) (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  h.complete.analytic.equality hk hr pop

end
end Shorter

#print axioms Shorter.low53
#print axioms Shorter.count
#print axioms Shorter.Test.complete
#print axioms Shorter.erdos_1020
#print axioms Shorter.equality
end Erdos1020.Pocket
