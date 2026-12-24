import Erdos1020General.Outer33Derive
import Erdos1020General.Outer33Cells05
import Erdos1020General.Outer33Cells06
import Erdos1020General.Outer33Cells09
import Erdos1020General.Outer33Cells13
import Erdos1020General.Outer33Cells25
import Erdos1020General.Outer33Cells49

/-! With at least 33 marks and rank at least 5, a near-line obstruction has exterior average strictly above 7/50. The small region is therefore empty there. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.From33
open Moments Saved
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

theorem all_ranges (r : ℕ) (hr : 5 ≤ r) : Checked r := by
  by_cases h5 : r ≤ 5
  · exact ⟨5,5,range5,by decide,⟨by omega,Or.inr h5⟩,cover5⟩
  by_cases h6 : r ≤ 8
  · exact ⟨6,8,range6,by decide,⟨by omega,Or.inr h6⟩,cover6⟩
  by_cases h9 : r ≤ 12
  · exact ⟨9,12,range9,by decide,⟨by omega,Or.inr h9⟩,cover9⟩
  by_cases h13 : r ≤ 24
  · exact ⟨13,24,range13,by decide,⟨by omega,Or.inr h13⟩,cover13⟩
  by_cases h25 : r ≤ 48
  · exact ⟨25,48,range25,by decide,⟨by omega,Or.inr h25⟩,cover25⟩
  exact ⟨49,0,range49,by decide,⟨by omega,Or.inl rfl⟩,cover49⟩

theorem proved : Goal := reduce (finish all_ranges)

theorem beyond (hm : 33 ≤ m) (h5 : 5 ≤ r) (p : Frame m r M T)
    (ht : T = ext n (m+1)) (o : Obstruction (m+1) r G H)
    (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1))
    (l : eMin (m+1) r ≤ excess r G H) (u : excess r G H ≤ eMin (m+1) r+1/10) :
    7/50 < exteriorAverage (m+1) r G H :=
  exterior proved hm h5 p ht o ls lt l u

theorem small_empty (hm : 33 ≤ m) (h5 : 5 ≤ r) {u : Setup n m r}
    (a : Admissible u .small) : False := small proved hm h5 a

#print axioms all_ranges
#print axioms proved
#print axioms beyond
#print axioms small_empty
end Erdos1020.Slice.Traces.Outer.Test.From33
