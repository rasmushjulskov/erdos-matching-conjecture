import Erdos1020General.RankAll

/-! The entire low region is excluded from 96 onward at every rank. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

theorem proved : Goal := close Test.Saved.covered

theorem beyond (hm : 96 ≤ m) {u : Setup n m r} (a : Admissible u .low)
    (ext : Outer.Goal) : False := excluded ext proved hm a

#print axioms proved
#print axioms beyond
end Erdos1020.Slice.Traces.Low
