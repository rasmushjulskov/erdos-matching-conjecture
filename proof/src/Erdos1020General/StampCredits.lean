import Erdos1020General.StampCuts

/-! Account for the individual strict inequalities separately from the
shared row proofs. The earlier point (m,r) = (4,3) is already excluded
by Shorter.pick and therefore supplies no additional saving. -/

namespace Erdos1020.Stamp.Credits
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def row : Spot := .horizontal 3 ⟨0,1,1,529⟩
def rank : Spot := .vertical 4 ⟨0,1,1,262⟩
def tight : Spot := .corner ⟨5,288,7,384⟩ ⟨7,192,11,288⟩

structure Proofs : Prop where
  horizontal : Done .low row
  vertical : Done .low rank
  rectangle : Done .medium tight

def received : Region → Spot → Bool
  | .low,.horizontal 3 ⟨0,1,1,529⟩ => true
  | .low,.vertical 4 ⟨0,1,1,262⟩ => true
  | .medium,.corner ⟨5,288,7,384⟩ ⟨7,192,11,288⟩ => true
  | _,_ => false

def plain : Chart := fun _ => []

def remaining (c : Chart) (z : Region) :=
  (pieces c z).filter (fun p => !(received z p))

theorem count : (zones.flatMap (remaining plain)).length = 6038 := by decide +kernel

theorem sections_count : (zones.flatMap (remaining sections)).length = 4546 := by decide +kernel

noncomputable section

def Tests (c : Chart) := ∀ z, z ≠ Region.high → ∀ p ∈ remaining c z, Done z p

theorem credited {z : Region} {p : Spot} (h : Proofs) (q : received z p = true) : Done z p := by
  unfold received at q
  split at q
  · exact h.horizontal
  · exact h.vertical
  · exact h.rectangle
  contradiction

theorem restore {c : Chart} (h : Proofs) (t : Tests c) : Trim.Tests c := by
  intro z hz p hp
  cases e : received z p with
  | true => exact credited h e
  | false => exact t z hz p (List.mem_filter.mpr ⟨hp,by simp [e]⟩)

theorem finish {c : Chart} (h : Proofs) (a : Proven c) (t : Tests c) : AnalyticInput :=
  Trim.solve a (restore h t)

theorem no_extra : Proven plain := by
  intro z _ d hd
  simp [plain] at hd

theorem all_cases (h : Proofs) (t : Tests plain) : Problem :=
  (finish h no_extra t).problem

end

#print axioms count
#print axioms sections_count
#print axioms restore
#print axioms finish
#print axioms all_cases
end Erdos1020.Stamp.Credits
