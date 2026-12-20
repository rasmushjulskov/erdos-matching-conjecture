import Erdos1020General.TwinColex

/-! Discrete shadow interpolation. Each consecutive secant supports the
whole binomial curve from above. Pick the secant bracketing the actual
number of holes and combine it with the two endpoint inequalities.
All weights are natural numbers, with common denominator c+p. -/

namespace Erdos1020.Twin
open Finset
open scoped FinsetFamily
variable {n m d s c p : ℕ} {A G H : Family n}

/-- The line through the points at t and t+1 has slope d/(t+1-d). -/
private lemma support (t u d : ℕ) :
    u.choose d * (t+1-d) + t.choose (d+1) * d ≤
    t.choose d * (t+1-d) + u.choose (d+1) * d := by
  cases d with
  | zero => simp
  | succ d =>
    rcases le_total u t with h | h
    · induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hi ih =>
        rw [Nat.choose_succ_succ i (d+1), Nat.choose_succ_succ i d] at ih
        have hmul := Nat.mul_le_mul_left (i.choose d)
          (show i-d ≤ t+1-(d+1) by omega)
        rw [← Nat.choose_succ_right_eq] at hmul
        linarith only [hmul, ih]
    · induction u, h using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        rw [Nat.choose_succ_succ i (d+1), Nat.choose_succ_succ i d]
        have hmul := Nat.mul_le_mul_left (i.choose d)
          (show t+1-(d+1) ≤ i-d by omega)
        rw [← Nat.choose_succ_right_eq] at hmul
        linarith only [hmul, ih]

private lemma bracket {v : ℕ} (hm : m < n) (lo : m.choose d ≤ v) (hi : v ≤ n.choose d) :
    ∃ t, m ≤ t ∧ t < n ∧ t.choose d ≤ v ∧ v ≤ (t+1).choose d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n.choose d ≤ v
    · exact ⟨n, by omega, by omega, h, hi⟩
    have ne : m ≠ n := fun e => h (e ▸ lo)
    obtain ⟨t, l, r, a, b⟩ := ih (by omega) (by omega)
    exact ⟨t, l, by omega, a, b⟩

theorem shadow_chord (size : d+1 ≤ m) (hm : m < n)
    (u : (A : Set (Finset (Fin n))).Sized (d+1))
    (lo : m.choose (d+1) ≤ A.card)
    (h : c * n.choose (d+1) + p * m.choose (d+1) ≤ (c+p) * A.card) :
    c * n.choose d + p * m.choose d ≤ (c+p) * (∂ A).card := by
  have cap : A.card ≤ n.choose (d+1) := by
    rw [← layer_size]
    exact card_le_card fun _ ha => in_layer.mpr (u ha)
  obtain ⟨t, mt, tn, l, r⟩ := bracket hm lo cap
  have line := secant tn (size.trans mt) u l r
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t+1-d by omega)
  linarith only [Nat.mul_le_mul_left (c+p) line, Nat.mul_le_mul_right d h,
    Nat.mul_le_mul_left c (support t n d), Nat.mul_le_mul_left p (support t m d)]

lemma star_split (n s r : ℕ) : star n s r + (n-s).choose r = n.choose r :=
  Nat.sub_add_cancel (Nat.choose_le_choose _ (Nat.sub_le _ _))

/-- The same fraction of the star bound propagates from any layer to
all lower sets whose every one-point completion lies in that layer. -/
theorem link_chord (size : d+1 ≤ n-s) (hs : 0 < s) (pos : 0 < c+p)
    (ug : ∀ a ∈ G, a.card = d+1) (uh : ∀ a ∈ H, a.card = d)
    (ins : Completes G H) (h : (c+p) * G.card ≤ p * star n s (d+1)) :
    (c+p) * H.card ≤ p * star n s d := by
  let U := layer n (d+1) \ G
  have u : (U : Set (Finset (Fin n))).Sized (d+1) :=
    fun _ m => in_layer.mp (mem_sdiff.mp m).1
  have count : U.card + G.card = n.choose (d+1) := by
    rw [← layer_size, ← card_sdiff_add_card_eq_card (show G ⊆ layer n (d+1) from
      fun _ m => in_layer.mpr (ug _ m))]
  have few : G.card ≤ star n s (d+1) :=
    Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right _ (by omega))) pos
  have split := star_split n s (d+1)
  have lo : (n-s).choose (d+1) ≤ U.card := by omega
  have weighted : c * n.choose (d+1) + p * (n-s).choose (d+1) ≤ (c+p) * U.card := by
    linarith only [h, congrArg (fun x => (c+p)*x) count, congrArg (fun x => p*x) split]
  have low := shadow_chord size (by omega) u lo weighted
  have sub : ∂ U ⊆ layer n d \ H := by
    intro b hb
    refine mem_sdiff.mpr ⟨in_layer.mpr (by simpa using u.shadow hb), ?_⟩
    obtain ⟨a, ha, x, hx, rfl⟩ := mem_shadow_iff.mp hb
    intro m
    have e := ins _ m x (notMem_erase _ _)
    rw [insert_erase hx] at e
    exact (mem_sdiff.mp ha).2 e
  have upper := Nat.add_le_add_right (card_le_card sub) H.card
  rw [card_sdiff_add_card_eq_card (show H ⊆ layer n d from fun _ m => in_layer.mpr (uh _ m)),
    layer_size] at upper
  linarith only [low, Nat.mul_le_mul_left (c+p) upper,
    congrArg (fun x => p*x) (star_split n s d)]

end Erdos1020.Twin
#print axioms Erdos1020.Twin.shadow_chord
#print axioms Erdos1020.Twin.link_chord
