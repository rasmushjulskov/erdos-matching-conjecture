import Erdos1020General.SectionSeries

/-! Generated from the rational hints by sectiontests.py. Each consecutive
group is checked in the kernel. A final zero covers every remaining rank. -/

namespace Erdos1020.Slice.Ordered.Sections.Ranks

set_option maxHeartbeats 4000000

theorem part4_0 : Covers 4 3 6 := by
  apply runs_ok (last := ⟨10,74000,490,9623,31314⟩)
    (l := [(3,⟨10,74000,490,2744,33924⟩),
      (4,⟨10,74000,490,6202,32489⟩),
      (5,⟨10,74000,490,8258,31754⟩)]) (by decide) (by decide)
  decide +kernel

theorem row4 : Covers 4 3 6 :=
  part4_0

#print axioms row4
end Erdos1020.Slice.Ordered.Sections.Ranks
