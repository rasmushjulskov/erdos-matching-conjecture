import Erdos1020General.OuterComplete
import Erdos1020General.OuterDerive
import Erdos1020General.OuterCover03
import Erdos1020General.OuterCover04
import Erdos1020General.OuterCover06
import Erdos1020General.OuterCover09
import Erdos1020General.OuterCover13
import Erdos1020General.OuterCover25
import Erdos1020General.OuterCover49

/-! A near-line obstruction with at least 96 marks has exterior average strictly above 13/50. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Test Test.Saved

theorem all_ranges (r : ℕ) (hr : 3 ≤ r) : Checked r := by
  by_cases h3 : r ≤ 3
  · exact ⟨3,3,range3,by decide,⟨by omega,Or.inr h3⟩,cover3⟩
  by_cases h4 : r ≤ 5
  · exact ⟨4,5,range4,by decide,⟨by omega,Or.inr h4⟩,cover4⟩
  by_cases h6 : r ≤ 8
  · exact ⟨6,8,range6,by decide,⟨by omega,Or.inr h6⟩,cover6⟩
  by_cases h9 : r ≤ 12
  · exact ⟨9,12,range9,by decide,⟨by omega,Or.inr h9⟩,cover9⟩
  by_cases h13 : r ≤ 24
  · exact ⟨13,24,range13,by decide,⟨by omega,Or.inr h13⟩,cover13⟩
  by_cases h25 : r ≤ 48
  · exact ⟨25,48,range25,by decide,⟨by omega,Or.inr h25⟩,cover25⟩
  exact ⟨49,0,range49,by decide,⟨by omega,Or.inl rfl⟩,cover49⟩

theorem proved : Goal := reduce (Test.finish all_ranges)

theorem beyond (hm : 96 ≤ m) (p : Frame m r M T)
    (ht : T = ext n (m+1)) (o : Obstruction (m+1) r G H)
    (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1))
    (l : eMin (m+1) r ≤ excess r G H) (u : excess r G H ≤ eMin (m+1) r+1/10) :
    13/50 < exteriorAverage (m+1) r G H :=
  exterior proved hm p ht o ls lt l u

#print axioms all_ranges
#print axioms proved
#print axioms beyond
end Erdos1020.Slice.Traces.Outer
