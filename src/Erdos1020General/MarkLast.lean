import Erdos1020General.MarkSecant

/-! A fractional family needs only weak monotonicity on the marks.
On a miss of the positive support the last mark fails with weight one. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q m d s t : ℕ} {M T X : Row n} {i j : Fin n} {G : Family n} {f : Row n → ℝ}

structure Last (M : Row n) (i : Fin n) : Prop where
  mem : i ∈ M
  top : ∀ j ∈ M, j ≤ i

theorem has_last (hm : 1 ≤ M.card) : ∃ i, Last M i :=
  ⟨M.max' (card_pos.mp hm),max'_mem _ _,fun _ hj => le_max' _ _ hj⟩

def worst (i : Fin n) (f : Row n → ℝ) (X : Row n) := 1-f (insert i X)

def lastCost (s : ℕ) (i : Fin n) (f : Row n → ℝ) (T : Row n) :=
  avg (layer (s-1) T) (worst i f)

theorem Last.compare (l : Last M i) (dec : Decreasing f) (off : Disjoint M X)
    (hj : j ∈ M) : f (insert i X) ≤ f (insert j X) := by
  rcases (l.top j hj).eq_or_lt with rfl|e
  · exact le_rfl
  exact dec.compare e (disjoint_left.mp off hj) (disjoint_left.mp off l.mem)

theorem Last.amount (l : Last M i) (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (X : Row n) :
    worst i f X ≤ (M.card:ℝ)*failed M f X := by
  rw [failed,← K5M2.sum_eq_card_mul_avg]
  exact single_le_sum (f := fun j => 1-f (insert j X))
    (fun _ _ => sub_nonneg.mpr (rf _).2) l.mem

theorem Last.worst_le (l : Last M i) (dec : Decreasing f) (off : Disjoint M X) :
    failed M f X ≤ worst i f X := by
  rw [failed,← avg_const (show M.Nonempty from ⟨i,l.mem⟩) (worst i f X)]
  exact avg_mono fun j hj => sub_le_sub_left (l.compare dec off hj) _

theorem Last.full (l : Last M i) (dec : Decreasing f) (off : Disjoint M X)
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y)
    (h : (accepts M G X).card < M.card) : worst i f X = 1 := by
  rw [worst,sub_eq_self]
  apply le_antisymm _ (rf _).1
  by_contra! a
  have eq : accepts M G X = M := by
    refine filter_true_of_mem fun j hj => ?_
    have e := (a.trans_le (l.compare dec off hj)).trans_le (df _)
    by_contra miss
    simp [ind,miss] at e
  rw [eq] at h
  exact h.false

theorem failure_count (hm : 1 ≤ M.card) (df : ∀ Y, f Y ≤ ind G Y) (X : Row n) :
    (M.card:ℝ)-(accepts M G X).card ≤ (M.card:ℝ)*failed M f X := by
  have a : failed M (ind G) X ≤ failed M f X :=
    avg_mono fun j _ => sub_le_sub_left (df _) _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))
  rw [failed_ind hm]
  have z : 0 < M.card := hm
  field_simp

theorem Last.refusal_price (l : Last M i) (dec : Decreasing f) (off : Disjoint M X)
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y)
    (hm : 2 ≤ M.card) (room : M.card-1+X.card ≤ q) (hd : d=1 ∨ d=2) :
    exclude q M G X ^ d ≤ lineCost M.card 0 (endpoint q X.card (M.card-1)^d)
      (failed M f X) (worst i f X) := by
  have up : endpoint q X.card (M.card-1)^d ≤ 1 :=
    pow_le_one₀ (by unfold endpoint; positivity) (endpoint_le _ _ _)
  have size : (accepts M G X).card ≤ M.card := card_filter_le _ _
  rcases size.eq_or_lt with h|h
  · rw [exclude,response,ite_eq_left h,zero_pow (by omega : d ≠ 0)]
    exact line_nonneg hm (by unfold endpoint; positivity) up
      (sub_nonneg.mpr (rf _).2) (l.amount rf _)
  rw [l.full dec off rf df h]
  simpa only [zero_add,exclude] using line_lower hm up (failure_count (by omega) df X)
    (secant_strict hm room (by omega : M.card-1 < M.card) hd h) 0

theorem mean_line {α : Type*} (L : Finset α) (m : ℕ) (b z : ℝ) (u v : α → ℝ) :
    avg L (fun i => lineCost m b z (u i) (v i)) = lineCost m b z (avg L u) (avg L v) := by
  simp only [lineCost,div_eq_mul_inv,avg_mul_right,avg_add,avg_mul_left]

theorem Last.mean_refusal (l : Last M i) (dec : Decreasing f) (off : Disjoint M T)
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y)
    (hm : 2 ≤ m) (sz : M.card=m) (room : m-1+(s-1) ≤ m*t-1) (hd : d=1 ∨ d=2) :
    avg (layer (s-1) T) (fun X => refusal m t M G X ^ d) ≤
      lineCost m 0 (endpoint (m*t-1) (s-1) (m-1)^d) (single s M f T) (lastCost s i f T) := by
  rw [single_mean,lastCost,← mean_line]
  refine avg_mono fun X hx => ?_
  obtain ⟨x,g⟩ := mem_powersetCard.mp hx
  simpa only [sz,g,refusal] using l.refusal_price dec (off.mono_right x) rf df (by omega)
    (by omega : M.card-1+X.card ≤ m*t-1) hd

#print axioms Last.full
#print axioms Last.mean_refusal
end Erdos1020.Slice.Traces
