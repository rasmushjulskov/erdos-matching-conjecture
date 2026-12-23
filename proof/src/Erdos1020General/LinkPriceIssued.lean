import Erdos1020General.LinkPriceQueue
import Erdos1020General.LinkPriceTrim
import Erdos1020General.StampQueueAll
import Erdos1020General.StampIntake

/-! Drop the middle slots by analytic exclusion, without asserting a
numerical receipt for them. A receipt received at any other slot retains
the original statement and index. -/

namespace Erdos1020.Stamp.Dispatch.Link
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim
variable {l : Atlas.Layouts} {ids : List ℕ}

theorem assembled (c : Mode) (a : Atlas.Correct l) (h : Credits.Proofs)
    (s : Signed l issued (kept c issued)) : AnalyticInput := by
  apply Credits.finish h link_proved
  intro z hz p hp
  obtain ⟨index,b⟩ := linked z hz
  obtain ⟨i,hi,e⟩ := locate c b.1 b.2 hp
  apply Receipt.done (l := l) _ a hz
  obtain ⟨ez,ep⟩ := Prod.mk.inj e
  rw [← ez,← ep]
  intro m r hm hr w
  exact s i hi hm hr w

theorem after_receipts (c : Mode) (a : Atlas.Correct l) (h : Credits.Proofs)
    (received : Signed l issued ids)
    (pending : Left l issued (removed c issued ++ ids)) : AnalyticInput := by
  apply assembled c a h
  intro i hi m r hm hr w
  by_cases v : i ∈ ids
  · exact received i v hm hr w
  obtain ⟨u,n⟩ := kept_spec.mp hi
  exact pending i u (by simp [n,v]) hm hr w

theorem after_schedule (c : Mode) (a : Atlas.Correct l) (h : Credits.Proofs)
    (prefixDone : Batch l issued 0 first)
    (pending : Signed l issued (suffix c)) :
    AnalyticInput := by
  apply assembled c a h
  intro i hi m r hm hr w
  rcases Nat.lt_or_ge i first with e|e
  · exact prefixDone i (Nat.zero_le _) e hm hr w
  exact pending i (suffix_spec.mpr ⟨e,hi⟩) hm hr w

#print axioms assembled
#print axioms after_receipts
#print axioms after_schedule
end Erdos1020.Stamp.Dispatch.Link
