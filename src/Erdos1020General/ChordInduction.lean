import Erdos1020General.GraphChord
import Erdos1020General.LS3HallDual

/-! The exact scope of the three certificate arguments. The analytic
and computational inputs remain explicit hypotheses in this module. -/

namespace Erdos1020

structure ChordInputs : Prop where
  three (r : ℕ) (hr : 3 ≤ r) : LSStatement 3 r
  four (r : ℕ) (hr : 3 ≤ r) : LSStatement 4 r
  step (k r : ℕ) (hk : 5 ≤ k) (hr : 3 ≤ r) :
    LSStatement (k-1) r → LSStatement k (r-1) →
    LSStatement (k-1) (r-1) → LSStatement k r

namespace ChordInputs

/-- Once both fixed-row bounds and the single induction step have been
established, the smaller hypotheses only ever decrease the sum of indices. -/
theorem chord (ch : ChordInputs) (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    LSStatement k r := by
  suffices general : ∀ d k r : ℕ, k + r ≤ d → 2 ≤ k → 2 ≤ r → LSStatement k r from
    general (k+r) k r le_rfl hk hr
  intro d
  induction d with
  | zero => intro k r h hk hr; omega
  | succ d ih =>
    intro k r h hk hr
    by_cases rank : r = 2
    · subst r
      exact ls_graph _ hk
    by_cases two : k = 2
    · subst k
      exact LS3Hall.ls_two _ (by omega)
    by_cases three : k = 3
    · subst k
      exact ch.three r (by omega)
    by_cases four : k = 4
    · subst k
      exact ch.four r (by omega)
    apply ch.step k r (by omega) (by omega)
    · apply ih <;> omega
    · apply ih <;> omega
    · apply ih <;> omega

theorem matching (ch : ChordInputs) (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    EMCStatement r k := by
  by_cases rank : r = 1
  · subst r
    exact emc_rank_one hk
  exact twinEndBridge hk hr (ch.chord k r hk (by omega))

theorem all_sizes (ch : ChordInputs) (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k := by
  split
  · exact f_of_lt_kr (by assumption)
  · exact ch.matching r k hr hk n (by rw [Nat.mul_comm]; omega)

#print axioms chord
#print axioms matching
#print axioms all_sizes

end ChordInputs
end Erdos1020
