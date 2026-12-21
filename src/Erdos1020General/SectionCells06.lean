import Erdos1020General.SectionSeries

/-! Generated from the rational hints by sectiontests.py. Each consecutive
group is checked in the kernel. A final zero covers every remaining rank. -/

namespace Erdos1020.Slice.Ordered.Sections.Ranks

set_option maxHeartbeats 4000000

theorem part6_0 : Covers 6 3 12 := by
  apply runs_ok (last := ⟨70,103500,680,8269,49789⟩)
    (l := [(3,⟨70,103500,680,1708,53374⟩),
      (4,⟨70,103500,680,3929,51809⟩),
      (5,⟨70,103500,680,5244,51055⟩),
      (6,⟨70,103500,680,6113,50625⟩),
      (7,⟨70,103500,680,6732,50352⟩),
      (8,⟨70,103500,680,7194,50165⟩),
      (9,⟨70,103500,680,7553,50031⟩),
      (10,⟨70,103500,680,7840,49930⟩),
      (11,⟨70,103500,680,8074,49852⟩)]) (by decide) (by decide)
  decide +kernel

theorem part6_1 : Covers 6 13 15 := by
  apply runs_ok (last := ⟨70,103500,680,8697,49747⟩)
    (l := [(13,⟨70,103500,680,8433,49767⟩),
      (14,⟨70,103500,680,8574,49755⟩)]) (by decide) (by decide)
  decide +kernel

theorem row6 : Covers 6 3 15 :=
  (part6_0).join part6_1

#print axioms row6
end Erdos1020.Slice.Ordered.Sections.Ranks
