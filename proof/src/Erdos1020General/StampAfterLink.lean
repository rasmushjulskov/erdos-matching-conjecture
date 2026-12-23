import Erdos1020General.LinkPriceIssued

/-! Assemble the proved middle exclusion with any completed initial
part of the existing queue. Ten positions in the scheduled part are
excluded. Three of the four historical pilots survive in the suffix.
All numbers below are positions in the original list of 4,609. -/
namespace Erdos1020.Stamp.Dispatch.Link
open Slice Dyad
variable {i a b t : ℕ} {l : Atlas.Layouts}

def three : List ℕ := [4300,4502,4581]

def extra : List ℕ := (suffix .full).filter fun i => !three.contains i

theorem extra_spec : i ∈ extra ↔ first ≤ i ∧ i ∈ kept .full issued ∧ i ∉ three := by
  simp only [extra,List.mem_filter,suffix_spec,Bool.not_eq_true',List.contains_eq_mem,
    decide_eq_false_iff_not, and_assoc]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
theorem saved_three : (suffix .full).filter three.contains = three := by decide +kernel

private theorem left_size {xs : List ℕ} (f : ℕ → Bool) (a : xs.length = 163)
    (b : xs.filter f = three) : (xs.filter fun i => !(f i)).length = 160 := by
  have v := partition_size xs f
  rw [b,a] at v
  change (xs.filter fun i => !(f i)).length + 3 = 163 at v
  omega

theorem extra_size : extra.length = 160 :=
  left_size three.contains full_suffix saved_three

def interval (a b : ℕ) := List.range' a (b-a)

theorem interval_spec : i ∈ interval a b ↔ a ≤ i ∧ i < b := by
  rw [interval,List.mem_range'_1]
  omega

def unfilled (t : ℕ) := interval t 241 ++ interval (max t 242) 243 ++
  interval (max t 244) 246 ++ interval (max t 254) first

theorem before (h : i < first) : i ∈ kept .full issued ↔
    i ∉ ([241,243,246,247,248,249,250,251,252,253] : List ℕ) := by
  have m : i ∈ scheduled .full issued ↔ i ∈ removed .full issued := by
    simp [scheduled,h]
  rw [full_slots.2] at m
  rw [kept_spec, and_iff_right (Nat.lt_trans h (by decide : first < length)), m]

theorem unfilled_spec : i ∈ unfilled t ↔ t ≤ i ∧ i < first ∧ i ∈ kept .full issued := by
  simp only [unfilled,List.mem_append,interval_spec]
  by_cases h : i < first
  · rw [before h]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold first at *
    omega
  · unfold first at *
    omega

def pending (t : ℕ) := unfilled t ++ extra

theorem pending_spec (ht : t ≤ first) :
    i ∈ pending t ↔ t ≤ i ∧ i ∈ kept .full issued ∧ i ∉ three := by
  rw [pending,List.mem_append,unfilled_spec,extra_spec]
  have k : i ∈ three → first ≤ i := by
    simp only [three,List.mem_cons,List.not_mem_nil,or_false,first]
    omega
  constructor
  · rintro (⟨h,u,v⟩|⟨h,u,v⟩)
    · exact ⟨h,v,fun w => (Nat.not_le_of_lt u) (k w)⟩
    · exact ⟨ht.trans h,u,v⟩
  · rintro ⟨h,u,v⟩
    rcases Nat.lt_or_ge i first with e|e
    · exact Or.inl ⟨h,e,u⟩
    · exact Or.inr ⟨e,u,v⟩

theorem pending_size : (pending t).length =
    241-t + (243-max t 242) + (246-max t 244) + (first-max t 254) + 160 := by
  simp only [pending,unfilled,interval,List.length_append,List.length_range',extra_size]

theorem early_size (h : t ≤ 241) : (pending t).length = 4424 - t := by
  rw [pending_size,first]
  omega

theorem late_size (h : 254 ≤ t) (ht : t ≤ first) : (pending t).length = 4434 - t := by
  rw [pending_size,first]
  unfold first at ht
  omega

theorem after_eight : (pending 8).length = 4416 := early_size (by decide)
theorem after_rank : (pending 280).length = 4154 := late_size (by decide) (by decide)
theorem after_run : (pending first).length = 160 := late_size (by decide) le_rfl

/-- Only indices that are still needed must have signs. -/
def Prefix (l : Atlas.Layouts) (t : ℕ) : Prop :=
  ∀ i, i < t → i ∈ kept .full issued → Sign l issued i

theorem every (h : Batch l issued 0 t) : Prefix l t := by
  intro i hi _
  exact h i (Nat.zero_le i) hi

theorem parts (ht : t ≤ first)
    (a : Batch l issued 0 241) (b : Batch l issued 242 243)
    (c : Batch l issued 244 246) (d : Batch l issued 254 t) : Prefix l t := by
  intro i hi e m r hm hr w
  have g := (before (Nat.lt_of_lt_of_le hi ht)).mp e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  by_cases e₁ : i < 241
  · exact a i (Nat.zero_le i) e₁ hm hr w
  by_cases e₂ : i < 243
  · exact b i (by omega) e₂ hm hr w
  by_cases e₃ : i < 246
  · exact c i (by omega) e₃ hm hr w
  exact d i (by omega) hi hm hr w

theorem finish (ht : t ≤ first) (p : Prefix l t) (h : Signed l issued three)
    (r : Signed l issued (pending t)) : Signed l issued (kept .full issued) := by
  intro i e m r' hm hr v
  by_cases u : i < t
  · exact p i u e hm hr v
  by_cases f : i ∈ three
  · exact h i f hm hr v
  exact r i ((pending_spec ht).mpr ⟨Nat.le_of_not_lt u,e,f⟩) hm hr v

theorem apply_proofs (a : Atlas.Correct l) (c : Credits.Proofs) (ht : t ≤ first)
    (p : Prefix l t) (h : Signed l issued three) (r : Signed l issued (pending t)) :
    AnalyticInput :=
  assembled .full a c (finish ht p h r)

#print axioms extra_spec
#print axioms saved_three
#print axioms extra_size
#print axioms before
#print axioms pending_spec
#print axioms pending_size
#print axioms after_eight
#print axioms after_rank
#print axioms after_run
#print axioms parts
#print axioms finish
#print axioms apply_proofs
end Erdos1020.Stamp.Dispatch.Link
