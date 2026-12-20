import Erdos1020General.ChordCut
import Mathlib.Tactic.FieldSimp

/-! The two density restrictions follow directly from the shadow chord.
Off a row, the same statement applies at the smaller parameters. -/

namespace Erdos1020
open Finset Twin
variable {k r n : ℕ} {G H : Family n}

namespace ChordCut

lemma room (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    r ≤ n-(k-1) := by
  have : k+r ≤ k*r := by nlinarith
  omega

lemma to_star (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (ug : ∀ X ∈ G, X.card = r) (sub : H ⊆ eligible k r G)
    (small : G.card ≤ star n (k-1) r) :
    H.card ≤ star n (k-1) (r-1) := by
  classical
  have rank : r-1+1 = r := by omega
  have v : ∀ Y ∈ H, Y.card = r-1 := fun _ h => in_layer.mp (mem_filter.mp (sub h)).1
  have complete : Completes G H := fun _ h => (mem_filter.mp (sub h)).2.1
  have h := link_chord (n := n) (s := k-1) (d := r-1) (c := 0) (p := 1)
    (by rw [rank]; exact room hk hr pop) (by omega) (by decide)
    (by rw [rank]; exact ug) v complete (by simpa only [zero_add,one_mul,rank] using small)
  simpa only [zero_add,one_mul] using h

/-- Under the two-layer inequality the lower layer never exceeds its
star size. This needs no separate comparison with a smaller clique. -/
theorem lower_bound (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (ls : LSStatement k r) (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = r)
    (sub : H ⊆ eligible k r G) :
    H.card ≤ star n (k-1) (r-1) := by
  by_cases small : G.card ≤ star n (k-1) r
  · exact to_star hk hr pop ug sub small
  have big := le_of_not_ge small
  have pos := Nat.choose_pos (room hk hr pop)
  subst n
  apply Nat.le_of_mul_le_mul_right _ pos
  have h := ls G sh ug
  have lower := Nat.mul_le_mul_right ((k*r-1-(k-1)).choose r) (card_le_card sub)
  have upper := Nat.mul_le_mul_right (star (k*r-1) (k-1) (r-1)) big
  have split := star_split (k*r-1) (k-1) r
  have a := congrArg (· * star (k*r-1) (k-1) (r-1)) split
  rw [Nat.add_mul] at a
  rw [Nat.mul_comm (star (k*r-1) (k-1) (r-1))]
  omega

variable (c : ChordCut k r n)

theorem upper_excess (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    star n (k-1) r < c.G.card := by
  by_contra! h
  have a := to_star hk hr pop c.uniform c.sub h
  apply c.above.not_ge
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ a)) ?_
  rw [Nat.mul_comm (star n (k-1) (r-1)),← Nat.add_mul,star_split]

theorem mass :
    ∑ Y ∈ layer n (r-1), c.weight Y = ((c.H.erase c.Y).card : ℚ) + c.theta := by
  classical
  have sub : c.H ⊆ layer n (r-1) := fun _ h => (mem_filter.mp (c.sub h)).1
  rw [← sum_subset sub (fun Y _ m => by
    have ne : Y ≠ c.Y := fun e => m (e.symm ▸ c.mem)
    simp [weight,ne,m]), ← add_sum_erase _ _ c.mem,at_row,add_comm]
  congr 1
  rw [sum_congr rfl (fun X h => c.below_row h)]
  simp

/-- D, E in Equation (1.2) before the final normalization. -/
def avoidance (n k j : ℕ) : ℚ := ((n-(k-1)).choose j : ℚ) / n.choose j

def g : ℚ := (c.G.card : ℚ)/n.choose r

def h : ℚ := (∑ Y ∈ layer n (r-1), c.weight Y) / (n.choose (r-1) : ℚ)

theorem affine (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    (1-avoidance n k (r-1))*c.g+avoidance n k r*c.h = 1-avoidance n k (r-1) := by
  have nr : r ≤ n := (room hk hr pop).trans (Nat.sub_le _ _)
  have u : (0 : ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos nr
  have l : (0 : ℚ) < n.choose (r-1) := by exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
  have eq := c.balanced
  unfold Twin.star at eq
  rw [Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _))] at eq
  unfold g h avoidance
  rw [mass]
  field_simp
  linarith only [eq]

#print axioms lower_bound
#print axioms upper_excess
#print axioms mass
#print axioms affine

end ChordCut
end Erdos1020
