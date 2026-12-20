import Erdos1020General.ChordCut
import Erdos1020General.ChordNested
import Erdos1020General.ChordJoint
import EMC.MomentsCompare

/-! Hypotheses on fractional admissible pairs. These apply both to a
trimmed violation of LS and to an ordinary pair on its equality line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

abbrev Row (n : ℕ) := Finset (Fin n)

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {a b t : ℝ}

def Decreasing (H : Row n → ℝ) : Prop :=
  ∀ (X : Row n) (i j : Fin n), i < j → j ∈ X → i ∉ X → H X ≤ H (insert i (X.erase j))

structure Pair (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop where
  shifted : IsLeftShifted G
  uniform : ∀ X ∈ G, X.card = r
  dec : Decreasing H
  range : ∀ Y, 0 ≤ H Y ∧ H Y ≤ 1
  support : ∀ Y, 0 < H Y → Y ∈ Twin.eligible k r G

def blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) (X : Row n) :=
  a * ind G X + b * nested (r-1) H X

def price (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b t : ℝ) (i : Fin n) :=
  coeff r (blend r G H a b) i / t

theorem decreasing_ind (sh : IsLeftShifted G) : Decreasing (ind G) := by
  intro X i j hij hj hi
  by_cases hx : X ∈ G
  · simp [ind, hx, sh i j hij X hx hj hi]
  simp [ind,hx]
  split <;> norm_num

theorem Pair.actual {L : Family n} (sh : IsLeftShifted G) (u : ∀ X ∈ G, X.card = r)
    (sl : IsLeftShifted L) (sub : L ⊆ Twin.eligible k r G) : Pair k r G (ind L) := by
  refine ⟨sh,u,decreasing_ind sl,?_,?_⟩
  · intro Y
    unfold ind
    split <;> norm_num
  intro Y hy
  by_contra bad
  have v : Y ∉ L := fun e => bad (sub e)
  simp [ind,v] at hy

theorem Pair.cut (c : ChordCut k r n) : Pair k r c.G (fun Y => (c.weight Y : ℝ)) := by
  have b (Y) : 0 ≤ c.weight Y ∧ c.weight Y ≤ 1 := by
    unfold ChordCut.weight
    split_ifs
    · norm_num
    · exact ⟨c.theta_bounds.1,c.theta_bounds.2.le⟩
    · norm_num
  refine ⟨c.upper,c.uniform,?_,fun Y => by exact_mod_cast b Y,?_⟩
  · intro X i j lt hj hi
    have h : c.weight X ≤ c.weight (insert i (X.erase j)) := by
      by_cases good : 0 < c.weight X
      · rw [c.strict_predecessor good lt hj hi]; exact (b X).2
      exact le_trans (le_of_not_gt good) (b _).1
    dsimp only
    exact_mod_cast h
  intro Y hy
  exact c.sub (c.supported (by exact_mod_cast hy))

theorem Decreasing.compare (h : Decreasing H) {i j : Fin n} {Y : Row n}
    (lt : i < j) (hi : i ∉ Y) (hj : j ∉ Y) : H (insert j Y) ≤ H (insert i Y) := by
  simpa only [erase_insert hj] using
    h (insert j Y) i j lt (mem_insert_self _ _) (by simp [lt.ne,hi])

theorem Decreasing.mono (h : Decreasing H) (r : ℕ) : ShiftMono r H := by
  intro i j lt X hx
  have e := (mem_powersetCard.mp hx).1
  apply h.compare lt
  · exact fun hi => (mem_sdiff.mp (e hi)).2 (by simp)
  exact fun hj => (mem_sdiff.mp (e hj)).2 (by simp)

theorem Decreasing.lift (h : Decreasing H) (hr : 2 ≤ r) :
    ShiftMono r (nested (r-1) H) := by
  intro i j lt X hx
  have e := (mem_powersetCard.mp hx).1
  have hi : i ∉ X := fun m => (mem_sdiff.mp (e m)).2 (by simp)
  have hj : j ∉ X := fun m => (mem_sdiff.mp (e m)).2 (by simp)
  have ht : 1 ≤ r-1 := by omega
  unfold nested
  rw [avg_insert X j hj _ ht, avg_insert X i hi _ ht]
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_left (avg_mono ?_) (by positivity)
  intro Y hY
  have sub := (mem_powersetCard.mp hY).1
  exact h.compare lt (fun m => hi (sub m)) (fun m => hj (sub m))

theorem Pair.ordered (h : Pair k r G H) (hr : 2 ≤ r) (hn : r < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : Antitone (price r G H a b t) := by
  have mono : ShiftMono r (blend r G H a b) := by
    intro i j lt X hx
    exact add_le_add (mul_le_mul_of_nonneg_left ((decreasing_ind h.shifted).mono r i j lt X hx) ha)
      (mul_le_mul_of_nonneg_left (h.dec.lift hr i j lt X hx) hb)
  have hp := coeff_antitone (by omega : 0 < r) (by rwa [Fintype.card_fin]) mono
  exact fun _ _ hij => div_le_div_of_nonneg_right (hp hij) ht

theorem price_sum (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b t : ℝ) :
    ∑ i, price r G H a b t i = 0 := by
  simp only [price, ← sum_div, sum_coeff, zero_div]

theorem Pair.cross (h : Pair k r G H) (hr : 2 ≤ r) (hn : r < n) :
    0 ≤ linearGram r (ind G) (nested (r-1) H) := by
  have pos : 0 < r := by omega
  have size : r < Fintype.card (Fin n) := by simpa
  have g := coeff_antitone pos size ((decreasing_ind h.shifted).mono r)
  have l := coeff_antitone pos size (h.dec.lift hr)
  have prod := (g.monovary l).sum_mul_sum_le_card_mul_sum
  rw [sum_coeff,zero_mul] at prod
  have cp : (0 : ℝ) < Fintype.card (Fin n) := by
    exact_mod_cast pos.trans size
  have e := nonneg_of_mul_nonneg_right prod cp
  have u := van_rest pos size (ind G)
  have v := (u.lin_mul (coeff r (nested (r-1) H))).mean (by decide)
  unfold linearGram linPart ip dot space
  unfold rest linPart at v
  simp only [sub_mul, avg_sub, avg_mul_left, avg_lin size.le (sum_coeff _ _), mul_zero,
    sub_zero, avg_mul_lin pos size (ind G) (sum_coeff _ _), sub_eq_zero] at v
  rw [← v]
  apply mul_nonneg (kap_pos_nat pos size).le
  simpa only [mul_comm] using e

theorem Pair.insert (h : Pair k r G H) {Y : Row n} (hy : 0 < H Y)
    {i : Fin n} (hi : i ∉ Y) : insert i Y ∈ G := by
  classical
  exact (mem_filter.mp (h.support Y hy)).2.1 i hi

theorem Pair.off (h : Pair k r G H) {X : Row n} (hx : X ∉ G)
    {i : Fin n} (hi : i ∈ X) : H (X.erase i) = 0 := by
  refine le_antisymm (le_of_not_gt fun p => hx ?_) (h.range _).1
  simpa only [insert_erase hi] using h.insert p (notMem_erase i X)

#print axioms Pair.cut
#print axioms Pair.actual
#print axioms Pair.ordered
#print axioms Pair.cross
#print axioms Pair.off
end Erdos1020.Slice
