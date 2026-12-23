import Erdos1020General.LinkPriceRoster

/-! Address-by-address semantics of the incremental cut. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

theorem link_difference {z : Region} {p : Spot} :
    (p ∈ pieces withRank z ∧ p ∉ linkDelta z) ↔ z = .middle ∧ p ∈ linkAdded := by
  by_cases h : z = .middle
  · subst z
    have r : retain withRank .middle p = true := rfl
    simp only [linkDelta,linkAdded,pieces,List.mem_filter,r, and_true, true_and,
      Bool.or_eq_true,Bool.not_eq_true']
    cases hb : retain beforeLink .middle p <;> cases hl : retain withLink .middle p <;> simp
  have r : retain withLink z p = retain withRank z p := by
    cases z <;> first | rfl | contradiction
  simp only [linkDelta,pieces,List.mem_filter,r,h,false_and,iff_false]
  exact fun q => q.2 ⟨q.1,by simp [q.1.2]⟩

theorem link_retains {m r : ℕ} {p : Spot} (a : Applies p m r) (h : ¬ LinkPrice.Range m r) :
    retain withLink .middle p = true := by
  by_cases v : (withLink .middle).any (fun b => b.covers p) = true
  · obtain ⟨d,k,e⟩ := List.any_eq_true.mp v
    have w := Band.covers_at a e
    apply False.elim
    apply h
    simp [withLink] at k
    rcases k with rfl | rfl | rfl | rfl
    all_goals
      simp [Band.contains,between,beyond] at w
      unfold LinkPrice.Range
      omega
  simp [retain,v]

theorem link_crossing {m r : ℕ} {p : Spot} (a : Applies p m r) (h : ¬ LinkPrice.Range m r)
    (hp : p ∈ pieces withRank .middle) :
    p ∈ pieces withLink .middle ∧ p ∈ linkDelta .middle := by
  have t := link_retains a h
  exact ⟨List.mem_filter.mpr ⟨(List.mem_filter.mp hp).1,t⟩,
    List.mem_filter.mpr ⟨hp,by simp [t]⟩⟩

#print axioms link_difference
#print axioms link_retains
#print axioms link_crossing
end Erdos1020.Stamp.Trim
