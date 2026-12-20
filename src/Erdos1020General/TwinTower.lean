import Erdos1020General.TwinChord

/-! The TwinEnd tower, in inequality form. We propagate a *single* pair
of clique/star weights through all last-vertex sections by Pascal's identity.
No conjecture on a smaller rank or a deeper link is needed. -/

namespace Erdos1020.Twin
open Finset
variable {n q k d s c p : ℕ}

lemma pascal (hs : s ≤ n) (r : ℕ) :
    star (n+1) s (r+1) = star n s (r+1) + star n s r := by
  have h := star_split (n+1) s (r+1)
  rw [show n+1-s = n-s+1 by omega, Nat.choose_succ_succ', Nat.choose_succ_succ'] at h
  have h₁ := star_split n s (r+1)
  have h₂ := star_split n s r
  omega

lemma start {G H : Family q} (size : d+2 ≤ q-s) (hs : 0 < s)
    (ug : ∀ a ∈ G, a.card = d+2) (uh : ∀ a ∈ H, a.card = d+1)
    (ins : Completes G H)
    (line : G.card * star q s (d+1) + H.card * (q-s).choose (d+2) ≤
      q.choose (d+2) * star q s (d+1)) :
    ∃ c p : ℕ, 0 < c+p ∧
      (c+p) * G.card ≤ c * q.choose (d+2) + p * star q s (d+2) ∧
      (c+p) * H.card ≤ p * star q s (d+1) := by
  by_cases small : G.card ≤ star q s (d+2)
  · refine ⟨0, 1, by decide, by simpa, ?_⟩
    exact link_chord size hs (by decide) ug uh ins (by simpa)
  let w := star q s (d+1)
  have positive : 0 < w := by
    have le := Nat.choose_le_choose (d+1) (show q-s+1 ≤ q by omega)
    rw [Nat.choose_succ_succ'] at le
    have h := Nat.choose_pos (show d ≤ q-s by omega)
    unfold w star
    omega
  have split := star_split q s (d+2)
  have bh : H.card ≤ w := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos size)
    have h := Nat.mul_le_mul_right w (le_of_not_ge small)
    change G.card * w + _ ≤ _ * w at line
    linarith only [line, h, congrArg (fun x => x*w) split]
  refine ⟨w-H.card, H.card, ?_⟩
  rw [Nat.sub_add_cancel bh]
  refine ⟨positive, ?_, le_of_eq (Nat.mul_comm _ _)⟩
  change G.card * w + _ ≤ _ * w at line
  linarith only [line, congrArg (fun x => x * q.choose (d+2)) (Nat.sub_add_cancel bh),
    congrArg (fun x => H.card*x) split]

lemma combine {F : Family (n+1)} (hs : s ≤ n)
    (a : (c+p) * (part F false).card ≤ c * q.choose (d+2) + p * star n s (d+2))
    (b : (c+p) * (part F true).card ≤ p * star n s (d+1)) :
    (c+p) * F.card ≤ c * q.choose (d+2) + p * star (n+1) s (d+2) := by
  rw [split_card F, Nat.mul_add, pascal hs, Nat.mul_add p, ← Nat.add_assoc]
  exact Nat.add_le_add a b

/-- Deletion is bounded by the mixture, and the link by its star term.
In the next step the new link splits into a subset of the previous link
and a family controlled by the shadow chord. -/
theorem tower (hk : 2 ≤ k) (eq : q = k*(d+2)-1) (size : d+2 ≤ q-(k-1))
    (ls : LSStatement k (d+2)) (hn : q ≤ n)
    (F : Family (n+1)) (sh : IsLeftShifted F) (u : ∀ a ∈ F, a.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) :
    ∃ c p : ℕ, 0 < c+p ∧
      (c+p) * (part F false).card ≤ c * q.choose (d+2) + p * star n (k-1) (d+2) ∧
      (c+p) * (part F true).card ≤ p * star n (k-1) (d+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    subst q
    apply start size (by omega) (delete_uniform u) (link_uniform u) (completes sh)
    have h := ls (part F false) (part_shifted sh false) (delete_uniform u)
    exact le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (card_le_card (first_link (by omega) sh u free))) _) h
  | succ n hn ih =>
    obtain ⟨c, p, pos, a, b⟩ := ih _ (part_shifted sh false) (delete_uniform u) (delete_free free)
    refine ⟨c, p, pos, combine (by omega) a b, ?_⟩
    have sub := (Nat.mul_le_mul_left (c+p) (card_le_card (next_link sh))).trans b
    have more := link_chord (show d+1 ≤ n-(k-1) by omega) (by omega) pos
      (delete_uniform (link_uniform u)) (link_uniform (link_uniform u))
      (completes (part_shifted sh true)) sub
    rw [split_card (part F true), Nat.mul_add, pascal (by omega), Nat.mul_add p]
    exact Nat.add_le_add sub more

theorem upper (hk : 2 ≤ k) (eq : q = k*(d+2)-1) (ls : LSStatement k (d+2))
    (hn : q ≤ n) (F : Family (n+1)) (u : ∀ a ∈ F, a.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) :
    F.card ≤ max (q.choose (d+2)) (star (n+1) (k-1) (d+2)) := by
  have size : d+2 ≤ q-(k-1) := by
    rw [eq, Nat.mul_succ k (d+1)]
    have h := Nat.mul_le_mul_right (d+1) hk
    omega
  obtain ⟨G, same, ug, fg, sh⟩ := shift_free F u free
  obtain ⟨c, p, pos, a, b⟩ := tower hk eq size ls hn G sh ug fg
  rw [← same]
  apply Nat.le_of_mul_le_mul_left _ pos
  refine (combine (by omega) a b).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
    (Nat.mul_le_mul_left _ (le_max_right _ _))

end Erdos1020.Twin
#print axioms Erdos1020.Twin.tower
#print axioms Erdos1020.Twin.upper
