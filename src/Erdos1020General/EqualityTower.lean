import Erdos1020General.EqualitySections

/-! No loss in a two-layer tower implies no loss in any earlier
section, even at a tie. Hence the local classification suffices. -/

namespace Erdos1020.Rigidity
open Finset Twin
variable {n k d q c p : ℕ} {F : Family (n+1)}

private lemma first_exact (pos : 0 < c+p)
    (a : (c+p)*(part F false).card = c*n.choose (d+2) + p*star n (k-1) (d+2))
    (b : (c+p)*(part F true).card = p*star n (k-1) (d+1)) :
    (part F false).card * star n (k-1) (d+1) +
      (part F true).card * (n-(k-1)).choose (d+2) =
      n.choose (d+2) * star n (k-1) (d+1) := by
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc (c+p) (part F true).card,a,b]
  linarith only [congrArg (fun x => p*star n (k-1) (d+1)*x) (star_split n (k-1) (d+2))]

private lemma endpoint {G : Family n}
    (size : d+2 ≤ n-(k-1))
    (a : (c+p)*G.card = c*n.choose (d+2) + p*star n (k-1) (d+2))
    (models : G = layer n (d+2) ∨ IsStar k (d+2) G) :
    (p = 0 ∧ Clique n (d+2) G) ∨ (c = 0 ∧ IsStar k (d+2) G) := by
  have pos := Nat.choose_pos size
  have split := star_split n (k-1) (d+2)
  rcases models with rfl | h
  · rw [layer_size] at a
    have eq : p*(n-(k-1)).choose (d+2) = 0 := by
      linarith only [a,congrArg (fun z => p*z) split]
    refine .inl ⟨(Nat.mul_eq_zero.mp eq).resolve_right pos.ne',univ,by simp,?_⟩
    simp
  rw [h.card,starSize] at a
  have eq : c*(n-(k-1)).choose (d+2) = 0 := by
    linarith only [a,congrArg (fun z => c*z) split]
  exact .inr ⟨(Nat.mul_eq_zero.mp eq).resolve_right pos.ne',h⟩

private lemma extend (size : d+2 ≤ n-(k-1)) (pos : 0 < c+p)
    (sh : IsLeftShifted F) (u : ∀ X ∈ F, X.card = d+2)
    (link : (c+p)*(part F true).card = p*star n (k-1) (d+1))
    (eq : (c+p)*F.card = c*q.choose (d+2) + p*star (n+1) (k-1) (d+2))
    (prev : (p = 0 ∧ Clique q (d+2) (part F false)) ∨
      (c = 0 ∧ IsStar k (d+2) (part F false))) :
    (p = 0 ∧ Clique q (d+2) F) ∨ (c = 0 ∧ IsStar k (d+2) F) := by
  rcases prev with ⟨zero,h⟩ | ⟨zero,h⟩
  · exact .inl (at_clique pos u zero h link)
  exact .inr (at_star size pos sh u zero h eq)

theorem tower_exact (hk : 2 ≤ k) (eq : q = k*(d+2)-1) (size : d+2 ≤ q-(k-1))
    (ls : LSStatement k (d+2)) (tight : TightChord k (d+2) q) (hn : q ≤ n)
    (F : Family (n+1)) (sh : IsLeftShifted F) (u : ∀ X ∈ F, X.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) : Tower n k d q F := by
  induction n, hn using Nat.le_induction with
  | base =>
    have inc := first_link (by omega) sh u free
    have line : (part F false).card * star q (k-1) (d+1) +
        (part F true).card * (q-(k-1)).choose (d+2) ≤
        q.choose (d+2) * star q (k-1) (d+1) := by
      subst q
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card inc)) _)
        (ls _ (part_shifted sh false) (delete_uniform u))
    obtain ⟨c,p,pos,a,b⟩ := start size (by omega) (delete_uniform u) (link_uniform u)
      (completes sh) line
    refine ⟨c,p,pos,a,b,?_⟩
    intro same
    obtain ⟨ta,tb⟩ := equal_layers (by omega) a b same
    have models := tight _ _ (part_shifted sh false) (delete_uniform u) (part_shifted sh true)
      inc (first_exact pos ta tb)
    exact extend size pos sh u tb same (endpoint size ta models)
  | succ n hn ih =>
    obtain ⟨c,p,pos,a,b,prev⟩ := ih _ (part_shifted sh false) (delete_uniform u) (delete_free free)
    have sub := (Nat.mul_le_mul_left (c+p) (card_le_card (next_link sh))).trans b
    have more := link_chord (show d+1 ≤ n-(k-1) by omega) (by omega) pos
      (delete_uniform (link_uniform u)) (link_uniform (link_uniform u))
      (completes (part_shifted sh true)) sub
    have upper := combine (by omega) a b
    have lower : (c+p)*(part F true).card ≤ p*star (n+1) (k-1) (d+1) := by
      rw [split_card (part F true),Nat.mul_add,pascal (by omega),Nat.mul_add p]
      exact Nat.add_le_add sub more
    refine ⟨c,p,pos,upper,lower,?_⟩
    intro same
    obtain ⟨ta,tb⟩ := equal_layers (by omega) upper lower same
    exact extend (by omega) pos sh u tb same (prev ta)

#print axioms tower_exact
end Erdos1020.Rigidity
