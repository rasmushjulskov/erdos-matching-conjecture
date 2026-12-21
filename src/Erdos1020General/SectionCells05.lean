import Erdos1020General.SectionSeries

/-! Generated from the rational hints by sectiontests.py. Each consecutive
group is checked in the kernel. A final zero covers every remaining rank. -/

namespace Erdos1020.Slice.Ordered.Sections.Ranks

set_option maxHeartbeats 4000000

theorem part5_0 : Covers 5 3 8 := by
  apply runs_ok (last := ⟨25,90000,570,8786,41523⟩)
    (l := [(3,⟨25,90000,570,2110,44810⟩),
      (4,⟨25,90000,570,4808,43253⟩),
      (5,⟨25,90000,570,6407,42478⟩),
      (6,⟨25,90000,570,7467,42024⟩),
      (7,⟨25,90000,570,8221,41729⟩)]) (by decide) (by decide)
  decide +kernel

theorem row5 : Covers 5 3 8 :=
  part5_0

#print axioms row5
end Erdos1020.Slice.Ordered.Sections.Ranks
