import Mathlib.Tactic

/-! Harmonic arrays on the subsets of a finite set. Every function on the
`a`-sets is a sum of inclusion transforms of harmonic arrays of degree at
most `a`, as long as `2*a ≤ N+1`. -/

open Finset
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α]

def up (g : Finset α → ℝ) (A : Finset α) : ℝ := ∑ i ∈ A, g (A.erase i)
def down (f : Finset α → ℝ) (B : Finset α) : ℝ := ∑ i ∈ Bᶜ, f (insert i B)
def inc (c : Finset α → ℝ) (X : Finset α) : ℝ := ∑ J ∈ X.powerset, c J

/-- Harmonic arrays of degree `d`. -/
structure Harm (d : ℕ) (c : Finset α → ℝ) : Prop where
  support : ∀ J, J.card ≠ d → c J = 0
  down : ∀ B, down c B = 0

theorem Harm.zero (d : ℕ) : Harm d (0 : Finset α → ℝ) :=
  ⟨fun _ _ => rfl, fun _ => by simp [Tri.down]⟩

omit [Fintype α] [DecidableEq α] in
@[simp] theorem inc_zero (X : Finset α) : inc 0 X = 0 := by simp [inc]

theorem Harm.comb {ι : Type*} {d : ℕ} (s : Finset ι) (a : ι → ℝ) {c : ι → Finset α → ℝ}
    (h : ∀ i ∈ s, Harm d (c i)) : Harm d (fun J => ∑ i ∈ s, a i * c i J) := by
  constructor
  · intro J hJ
    exact sum_eq_zero fun i hi => by rw [(h i hi).support J hJ, mul_zero]
  · intro B
    unfold Tri.down
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ ((h i hi).down B)

omit [Fintype α] [DecidableEq α] in
theorem inc_comb {ι : Type*} (s : Finset ι) (a : ι → ℝ) (c : ι → Finset α → ℝ) (X : Finset α) :
    inc (fun J => ∑ i ∈ s, a i * c i J) X = ∑ i ∈ s, a i * inc (c i) X := by
  unfold inc
  rw [sum_comm]
  simp_rw [mul_sum]

omit [Fintype α] in
theorem erase_powerset {X : Finset α} (i : α) :
    (X.erase i).powerset = X.powerset.filter (i ∉ ·) := by
  ext J
  simp only [mem_powerset, mem_filter, subset_erase]

theorem Harm.sum_erase {d : ℕ} {c : Finset α → ℝ} (h : Harm d c) (X : Finset α) :
    ∑ i ∈ X, inc c (X.erase i) = ((X.card : ℝ) - d) * inc c X := by
  unfold inc
  simp_rw [erase_powerset, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← sdiff_eq_filter,
    card_sdiff_of_subset (mem_powerset.mp hJ), Nat.cast_sub (card_le_card (mem_powerset.mp hJ))]
  by_cases hd : J.card = d
  · rw [hd]
  · rw [h.support J hd, mul_zero, mul_zero]

omit [Fintype α] in
theorem inc_insert (c : Finset α → ℝ) {X : Finset α} {i : α} (hi : i ∉ X) :
    inc c (insert i X) = inc c X + ∑ J ∈ X.powerset, c (insert i J) :=
  sum_powerset_insert hi c

theorem Harm.outer {d : ℕ} {c : Finset α → ℝ} (h : Harm d c) (X : Finset α) :
    ∑ i ∈ Xᶜ, ∑ J ∈ X.powerset, c (insert i J) = -(d * inc c X) := by
  rw [sum_comm]
  have one (J) (hJ : J ∈ X.powerset) :
      ∑ i ∈ Xᶜ, c (insert i J) = -∑ i ∈ X \ J, c (insert i J) := by
    have hs := mem_powerset.mp hJ
    have e := h.down J
    unfold Tri.down at e
    have hu : Jᶜ = Xᶜ ∪ (X \ J) := by
      ext i; simp only [mem_compl, mem_union, mem_sdiff]
      constructor
      · intro hi; tauto
      · rintro (hi | hi)
        · exact fun m => hi (hs m)
        · exact hi.2
    have hd : Disjoint Xᶜ (X \ J) := by
      rw [disjoint_left]; intro i hi hj
      exact (mem_compl.mp hi) (mem_sdiff.mp hj).1
    rw [hu, sum_union hd] at e
    linarith
  rw [sum_congr rfl one, sum_neg_distrib, neg_inj]
  have swap : ∑ J ∈ X.powerset, ∑ i ∈ X \ J, c (insert i J) =
      ∑ i ∈ X, ∑ J ∈ (X.erase i).powerset, c (insert i J) := by
    apply sum_comm'
    intro J i
    simp only [mem_powerset, mem_sdiff, subset_erase]
    tauto
  have two (i) (hi : i ∈ X) : ∑ J ∈ (X.erase i).powerset, c (insert i J) =
      ∑ K ∈ X.powerset, if i ∈ K then c K else 0 := by
    have e := sum_powerset_insert (notMem_erase i X) (fun K => if i ∈ K then c K else 0)
    rw [insert_erase hi] at e
    have z : ∑ t ∈ (X.erase i).powerset, (if i ∈ t then c t else 0) = 0 :=
      sum_eq_zero fun J hJ => ite_eq_right fun m => (notMem_erase i X) (mem_powerset.mp hJ m)
    rw [e, z, zero_add]
    exact sum_congr rfl fun J _ => by simp
  rw [swap, sum_congr rfl two, sum_comm, inc, mul_sum]
  refine sum_congr rfl fun K hK => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter,
    inter_eq_right.mpr (mem_powerset.mp hK)]
  by_cases hd : K.card = d
  · rw [hd]
  · rw [h.support K hd, mul_zero, mul_zero]

theorem Harm.sum_insert {d : ℕ} {c : Finset α → ℝ} (h : Harm d c) (X : Finset α) :
    ∑ i ∈ Xᶜ, inc c (insert i X) = ((Fintype.card α : ℝ) - X.card - d) * inc c X := by
  rw [sum_congr rfl fun i hi => inc_insert c (mem_compl.mp hi), sum_add_distrib, h.outer,
    sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ X)]
  ring

/-! ### Decomposition -/

theorem adjoint (u k : Finset α → ℝ) : ∑ X, u X * up k X = ∑ B, down u B * k B := by
  unfold up down
  simp_rw [mul_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,i⟩ h; simp
  · rintro ⟨B,i⟩ h; simp
  · rintro ⟨X,i⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    simp [insert_erase h]
  · rintro ⟨B,i⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_compl] at h
    simp [erase_insert h]
  · rintro ⟨X,i⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    simp [insert_erase h]

theorem down_up (g : Finset α → ℝ) (B : Finset α) :
    down (up g) B = up (down g) B + ((Fintype.card α : ℝ) - 2 * B.card) * g B := by
  have l : down (up g) B = ((Fintype.card α : ℝ) - B.card) * g B +
      ∑ i ∈ Bᶜ, ∑ j ∈ B, g (insert i (B.erase j)) := by
    unfold down up
    rw [← Nat.cast_sub (card_le_univ B), ← card_compl, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_compl.mp hi
    rw [Finset.sum_insert hi, erase_insert hi]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [erase_insert_of_ne (fun e => hi (by rwa [e]))]
  have r : up (down g) B = B.card * g B + ∑ j ∈ B, ∑ i ∈ Bᶜ, g (insert i (B.erase j)) := by
    unfold down up
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    beta_reduce
    rw [compl_erase, Finset.sum_insert (by simpa using hj), insert_erase hj]
  rw [l, r, sum_comm]
  ring

theorem split (a : ℕ) (ha : 2 * a < Fintype.card α) (f : Finset α → ℝ) :
    ∃ g : Finset α → ℝ, ∀ B, B.card = a → down (up g) B = down f B := by
  let P : (Finset α → ℝ) →ₗ[ℝ] (Finset α → ℝ) :=
    { toFun := fun g B => if B.card = a then down (up g) B else g B
      map_add' := by
        intro g h; ext B
        simp only [Pi.add_apply, down, up]
        split_ifs <;> simp [sum_add_distrib]
      map_smul' := by
        intro s g; ext B
        simp only [Pi.smul_apply, down, up, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp [mul_sum] }
  have inj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have off (B) (hB : B.card ≠ a) : g B = 0 := by
      have h := congrFun hg B
      simpa [P, hB] using h
    have on (B) (hB : B.card = a) : down (up g) B = 0 := by
      have h := congrFun hg B
      simpa [P, hB] using h
    have zero : ∑ B, down (up g) B * g B = 0 := by
      refine sum_eq_zero fun B _ => ?_
      by_cases hB : B.card = a
      · rw [on B hB, zero_mul]
      · rw [off B hB, mul_zero]
    have sq : ∑ B, g B * up (down g) B = ∑ B, down g B * down g B := adjoint _ _
    have key : ∑ B, down (up g) B * g B =
        ∑ B, down g B * down g B + ((Fintype.card α : ℝ) - 2 * a) * ∑ B, g B * g B := by
      rw [← sq, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun B _ => ?_
      rw [down_up]
      by_cases hB : B.card = a
      · rw [hB]; ring
      · rw [off B hB]; ring
    have p1 : 0 ≤ ∑ B, down g B * down g B := sum_nonneg fun B _ => mul_self_nonneg _
    have p2 : (0:ℝ) < (Fintype.card α : ℝ) - 2 * a := by
      have : (2:ℝ) * a < Fintype.card α := by exact_mod_cast ha
      linarith
    have p3 : ∑ B, g B * g B ≤ 0 := by
      by_contra! h
      have := mul_pos p2 h
      linarith
    ext B
    have p4 : g B * g B ≤ ∑ B, g B * g B :=
      single_le_sum (f := fun B => g B * g B) (fun B _ => mul_self_nonneg _) (mem_univ B)
    exact mul_self_eq_zero.mp (le_antisymm (p4.trans p3) (mul_self_nonneg _))
  obtain ⟨g, hg⟩ := LinearMap.injective_iff_surjective.mp inj
    (fun B => if B.card = a then down f B else 0)
  refine ⟨g, fun B hB => ?_⟩
  have h := congrFun hg B
  simpa [P, hB] using h

theorem decompose (a : ℕ) (ha : 2 * a ≤ Fintype.card α + 1) (f : Finset α → ℝ) :
    ∃ c : ℕ → Finset α → ℝ, (∀ d, Harm d (c d)) ∧ (∀ d, a < d → c d = 0) ∧
      ∀ X, X.card = a → f X = ∑ d ∈ range (a+1), inc (c d) X := by
  induction a generalizing f with
  | zero =>
    refine ⟨fun d => if d = 0 then fun J => if J.card = 0 then f J else 0 else 0, ?_, ?_, ?_⟩
    · intro d
      rcases eq_or_ne d 0 with rfl | hd
      · refine ⟨fun J hJ => by simp [hJ], fun B => ?_⟩
        refine sum_eq_zero fun i hi => ?_
        simp
      · simp only [hd, ↓reduceIte]; exact .zero d
    · intro d hd; simp [hd.ne']
    · intro X hX
      rw [card_eq_zero.mp hX]; simp [inc]
  | succ a ih =>
    obtain ⟨g, hg⟩ := split a (by omega) f
    obtain ⟨c, hc, big, he⟩ := ih (by omega) g
    let h : Finset α → ℝ := fun X => if X.card = a+1 then f X - up g X else 0
    have hh : Harm (a+1) h := by
      refine ⟨fun J hJ => by simp [h, hJ], fun B => ?_⟩
      by_cases hB : B.card = a
      · have e : down h B = down f B - down (up g) B := by
          unfold down
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun i hi => ?_
          simp [h, card_insert_of_notMem (mem_compl.mp hi), hB]
        rw [e, hg B hB, sub_self]
      · refine sum_eq_zero fun i hi => ?_
        simp [h, card_insert_of_notMem (mem_compl.mp hi), hB]
    refine ⟨fun d => if d = a+1 then h else fun J => ((a:ℝ)+1-d) * c d J, ?_, ?_, ?_⟩
    · intro d
      dsimp only
      split_ifs with e
      · rw [e]; exact hh
      · simpa using Harm.comb {()} (fun _ => (a:ℝ)+1-d) (fun _ _ => hc d)
    · intro d hd
      have e : d ≠ a+1 := by omega
      ext J
      simp [e, big d (by omega)]
    · intro X hX
      rw [sum_range_succ]
      simp only [↓reduceIte]
      have top : inc h X = f X - up g X := by
        unfold inc
        rw [sum_eq_single X]
        · simp [h, hX]
        · intro J hJ ne
          apply hh.support
          intro e
          exact ne (eq_of_subset_of_card_le (mem_powerset.mp hJ) (by omega))
        · simp
      have low : ∑ d ∈ range (a+1),
          inc (if d = a+1 then h else fun J => ((a:ℝ)+1-d) * c d J) X = up g X := by
        have s1 (i) (hi : i ∈ X) : g (X.erase i) = ∑ d ∈ range (a+1), inc (c d) (X.erase i) :=
          he _ (by rw [card_erase_of_mem hi, hX]; rfl)
        rw [up, sum_congr rfl s1, sum_comm]
        refine sum_congr rfl fun d hd => ?_
        have hd := mem_range.mp hd
        rw [ite_eq_right (by omega), (hc d).sum_erase, hX]
        simp only [inc, mul_sum]
        push_cast; rfl
      rw [top, low]; ring

#print axioms decompose
end Erdos1020.Tri
