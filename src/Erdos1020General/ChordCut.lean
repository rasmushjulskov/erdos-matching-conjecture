import Erdos1020General.ChordInduction
import Erdos1020General.K3Shift
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic

namespace Erdos1020
open Finset Twin

/-- Two nested shifted lower families differ by one row. The weighted
score crosses the threshold between them, with the upper family fixed. -/
structure ChordCut (k r n : ℕ) where
  G : Family n
  H : Family n
  Y : Finset (Fin n)
  upper : IsLeftShifted G
  uniform : ∀ X ∈ G, X.card = r
  lower : IsLeftShifted H
  sub : H ⊆ eligible k r G
  mem : Y ∈ H
  trimmed : IsLeftShifted (H.erase Y)
  below : G.card * star n (k-1) (r-1) + (H.erase Y).card * (n-(k-1)).choose r ≤
    n.choose r * star n (k-1) (r-1)
  above : n.choose r * star n (k-1) (r-1) <
    G.card * star n (k-1) (r-1) + H.card * (n-(k-1)).choose r

def ChordExclusion : Prop :=
  ∀ k r : ℕ, 4 ≤ k → 3 ≤ r →
    LSStatement (k-1) r → LSStatement k (r-1) → LSStatement (k-1) (r-1) →
    IsEmpty (ChordCut k r (k*r-1))

namespace ChordCut
variable {k r n : ℕ}

private lemma remove_top {H : Family n} (sh : IsLeftShifted H) (ne : H.Nonempty) :
    ∃ Y ∈ H, IsLeftShifted (H.erase Y) := by
  -- Same largest-label-sum criterion as SliceExtremal, without external imports.
  obtain ⟨Y,hy,top⟩ := H.exists_max_image (fun a => ∑ i ∈ a, i.val) ne
  refine ⟨Y,hy,?_⟩
  intro i j ij X hx hj hi
  have mx := mem_of_mem_erase hx
  refine mem_erase.mpr ⟨?_, sh i j ij X mx hj hi⟩
  intro h
  have dec : (∑ z ∈ insert i (X.erase j), z.val) < ∑ z ∈ X, z.val := by
    rw [sum_insert (fun m => hi (mem_of_mem_erase m))]
    exact (Nat.add_lt_add_right (show i.val < j.val from ij) _).trans_eq
      (add_sum_erase X Fin.val hj)
  rw [h] at dec
  exact dec.not_ge (top X mx)

/-- Take a shifted violating lower family of least cardinality. -/
theorem of_failure (fail : ¬ LSStatement k r) : Nonempty (ChordCut k r (k*r-1)) := by
  classical
  dsimp only [LSStatement] at fail
  push Not at fail
  obtain ⟨G,sh,unif,large⟩ := fail
  let n := k*r-1
  let cost := star n (k-1) (r-1)
  let delta := (n-(k-1)).choose r
  let bad (H : Family n) := IsLeftShifted H ∧ H ⊆ eligible k r G ∧
     n.choose r * cost < G.card*cost + H.card*delta
  let L := univ.filter bad
  have initial : eligible k r G ∈ L :=
    mem_filter.mpr ⟨mem_univ _,eligible_shifted sh,Subset.rfl,large⟩
  obtain ⟨H,hH,small⟩ := L.exists_min_image card ⟨_,initial⟩
  obtain ⟨lower,sub,h⟩ := (mem_filter.mp hH).2
  have ne : H.Nonempty := by
    by_contra! empty
    have le : G.card ≤ n.choose r := by
      rw [← layer_size]
      exact card_le_card fun _ h => in_layer.mpr (unif _ h)
    simp only [empty,card_empty,zero_mul,add_zero] at h
    exact h.not_ge (Nat.mul_le_mul_right _ le)
  obtain ⟨Y,hy,shifted⟩ := remove_top lower ne
  refine ⟨G,H,Y,sh,unif,lower,sub,hy,shifted,?_,h⟩
  by_contra! too_large
  exact (card_erase_lt_of_mem hy).not_ge (small _ (mem_filter.mpr
    ⟨mem_univ _,shifted,(erase_subset Y H).trans sub,too_large⟩))

theorem excludes (c : ChordCut k r (k*r-1)) : ¬ LSStatement k r := by
  intro ok
  have bound := ok c.G c.upper c.uniform
  exact c.above.not_ge (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (card_le_card c.sub)) _) bound)

theorem iff_empty : LSStatement k r ↔ IsEmpty (ChordCut k r (k*r-1)) := by
  constructor
  · exact fun h => ⟨fun c => c.excludes h⟩
  intro he
  by_contra h
  exact (of_failure h).elim he.false

variable (c : ChordCut k r n)

def gap : ℕ := n.choose r * star n (k-1) (r-1) -
  (c.G.card * star n (k-1) (r-1) + (c.H.erase c.Y).card * (n-(k-1)).choose r)

theorem gap_lt : c.gap < (n-(k-1)).choose r := by
  have h := c.above
  rw [← card_erase_add_one c.mem, Nat.succ_mul] at h
  unfold gap
  have t := c.below
  omega

def theta : ℚ := c.gap / ((n-(k-1)).choose r : ℚ)

include c in
theorem slope_pos : (0 : ℚ) < (n-(k-1)).choose r := by
  have h := lt_of_le_of_lt (Nat.zero_le _) c.gap_lt
  exact_mod_cast h

theorem theta_bounds : 0 ≤ c.theta ∧ c.theta < 1 := by
  constructor
  · exact div_nonneg (by positivity) c.slope_pos.le
  · exact (div_lt_one c.slope_pos).mpr (by exact_mod_cast c.gap_lt)

/-- The upper layer is Boolean. Just one lower row is allowed fractional weight. -/
def weight (X : Finset (Fin n)) : ℚ :=
  if X ∈ c.H.erase c.Y then 1 else if X = c.Y then c.theta else 0

theorem at_row : c.weight c.Y = c.theta := by simp [weight]

theorem below_row {X : Finset (Fin n)} (hx : X ∈ c.H.erase c.Y) : c.weight X = 1 :=
  ite_eq_left hx

theorem supported {X : Finset (Fin n)} (hx : 0 < c.weight X) : X ∈ c.H := by
  unfold weight at hx
  split_ifs at hx with h g
  · exact mem_of_mem_erase h
  · exact g.symm ▸ c.mem
  · exact (lt_irrefl _ hx).elim

theorem strict_predecessor {X : Finset (Fin n)} (hx : 0 < c.weight X)
    {i j : Fin n} (lt : i < j) (hj : j ∈ X) (hi : i ∉ X) :
    c.weight (insert i (X.erase j)) = 1 := by
  apply c.below_row
  have h := c.supported hx
  by_cases e : X = c.Y
  · refine mem_erase.mpr ⟨?_,c.lower i j lt _ h hj hi⟩
    rw [← e]
    exact fun eq => hi (eq ▸ (mem_insert_self i (X.erase j)))
  exact c.trimmed i j lt X (mem_erase.mpr ⟨e,h⟩) hj hi

theorem thresholds {u : ℚ} (hu : 0 < u) (one : u ≤ 1) (X : Finset (Fin n)) :
    u ≤ c.weight X ↔ X ∈ (if u ≤ c.theta then c.H else c.H.erase c.Y) := by
  by_cases he : X = c.Y
  · rw [he,c.at_row]
    split <;> simp_all [c.mem]
  by_cases m : X ∈ c.H
  · have off := mem_erase.mpr ⟨he,m⟩
    rw [c.below_row off]
    split <;> simp [m,off,one]
  split <;> simp [weight,he,m,hu.not_ge]

theorem balanced :
    (c.G.card : ℚ) * star n (k-1) (r-1) +
    ((c.H.erase c.Y).card + c.theta) * (n-(k-1)).choose r =
    (n.choose r : ℚ) * star n (k-1) (r-1) := by
  have h := Nat.add_sub_of_le c.below
  rw [add_mul,theta,div_mul_cancel₀ _ c.slope_pos.ne',← add_assoc]
  change c.G.card * star n (k-1) (r-1) + (c.H.erase c.Y).card *
    (n-(k-1)).choose r + c.gap = n.choose r * star n (k-1) (r-1) at h
  exact_mod_cast h

#print axioms of_failure
#print axioms iff_empty
#print axioms theta_bounds
#print axioms strict_predecessor
#print axioms thresholds
#print axioms balanced

end ChordCut
end Erdos1020
