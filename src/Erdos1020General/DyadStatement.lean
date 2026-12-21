import Erdos1020General.DyadTheorem

/-! The full parameter range of the public formulation, including matching size one. -/

namespace Erdos1020

/-- At matching size one an admissible family contains no edge. -/
theorem one_free {V : Type*} [DecidableEq V] (F : Finset (Finset V)) :
    ¬ F.HasHypergraphMatching 1 ↔ F = ∅ := by
  constructor
  · intro hm
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro X hX
    apply hm
    exact ⟨{X}, Finset.singleton_subset_iff.mpr hX, by simp, by simp⟩
  · rintro rfl ⟨M,sub,num,_⟩
    have e : M = ∅ := Finset.subset_empty.mp sub
    simp [e] at num

theorem single_size (n r : ℕ) : f n r 1 = 0 := by
  let : DecidablePred (fun F : Finset (Finset (Fin n)) => ¬ F.HasHypergraphMatching 1) :=
    fun _ => Classical.propDecidable _
  apply Nat.eq_zero_of_le_zero
  unfold f Hypergraph.extremalNumber
  refine Finset.sup_le_iff.mpr fun F h => ?_
  rw [Finset.mem_filter] at h
  have e := (one_free F).mp h.2
  simp [e]

theorem single_statement (r : ℕ) (hr : 1 ≤ r) : EMCStatement r 1 := by
  intro n _
  rw [single_size, emcBound, Nat.mul_one, Nat.choose_eq_zero_of_lt (by omega : r-1 < r),
    Nat.sub_eq_zero_of_le (Nat.choose_le_choose r (by omega : n ≤ n - 1 + 1)), max_self]

/-- The problem type at formal-conjectures revision 9097e2f9. -/
def Problem : Prop :=
  ∀ (r : ℕ) (_hr : 3 ≤ r) (n k : ℕ) (_hk : 0 < k) (_hrk : r * k - 1 ≤ n),
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)

theorem Slice.AnalyticInput.all_positive (h : Slice.AnalyticInput)
    (r k : ℕ) (hr : 1 ≤ r) (hk : 0 < k) : EMCStatement r k := by
  by_cases e : k = 1
  · subst k
    exact single_statement r hr
  exact h.matching r k hr (by omega)

theorem Slice.AnalyticInput.problem (h : Slice.AnalyticInput) : Problem := by
  intro r hr n k hk hrk
  exact h.all_positive r k (by omega) hk n hrk

namespace Dyad

theorem Passed.problem (h : Passed) : Problem := h.complete.problem

theorem problem {w : Domains.Region → Spot → ByteArray} (ok : verify w = true) : Problem :=
  (verify_passed ok).problem

theorem full {w : Domains.Region → Spot → ByteArray} (ok : verify w = true)
    (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) :=
  problem ok r hr n k hk hrk

end Dyad

#print axioms one_free
#print axioms single_size
#print axioms single_statement
#print axioms Slice.AnalyticInput.all_positive
#print axioms Slice.AnalyticInput.problem
#print axioms Dyad.Passed.problem
#print axioms Dyad.problem
#print axioms Dyad.full
end Erdos1020
