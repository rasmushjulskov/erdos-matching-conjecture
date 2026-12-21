import Erdos1020General.SectionQuarter
import Erdos1020General.SectionFar

/-! Complete the large matching-size range by joining the checked axes and corner. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

def horizontalRows := (List.range' 3 21).all (fun r => axisX 0 r 1 32)
def verticalRows := (List.range' 16 8).all (fun k => axisY 1 k 1 48)

set_option maxHeartbeats 6000000 in
theorem small_ranks : horizontalRows = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem last_sizes : verticalRows = true := by decide +kernel

theorem large_finish {k r : ℕ} (hk : 16 ≤ k) (hr : 3 ≤ r) :
    Finish ((k+1)*r-1) k r := by
  rcases le_or_gt 24 r with rr|rr
  · rcases le_or_gt 24 k with mm|mm
    · exact at_infinity mm rr
    exact dy hk rr (List.all_eq_true.mp last_sizes k
      (List.mem_range'_1.mpr ⟨hk,by omega⟩))
  exact dx hk hr (List.all_eq_true.mp small_ranks r
    (List.mem_range'_1.mpr ⟨hr,by omega⟩))

open Traces Traces.Moments

theorem far_large {n k r : ℕ} (hk : 16 ≤ k) {u : Setup n k r} :
    ¬ Admissible u .far := by
  intro o
  have p : n = (k+1)*r-1 := o.frame.ground
  subst n
  exact excluded (by omega) (large_finish hk o.frame.hr) o

#print axioms small_ranks
#print axioms last_sizes
#print axioms large_finish
#print axioms far_large
end Erdos1020.Slice.Ordered.Sections
