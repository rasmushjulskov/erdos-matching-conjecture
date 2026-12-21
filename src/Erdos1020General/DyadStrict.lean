import Erdos1020General.DyadPricing

/-! The same weighted expression is nonnegative for a genuine moment table. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice.Certificate Slice.Traces.Moments Symbolic Erdos1020.Domains
noncomputable section

variable {m r : ℕ} {u : Setup n m r} {z : Region}

theorem as_vector {l : List ℝ} (h : l.length = n) :
    ∃ a : Fin n → ℝ, Align (readAt a) 0 l := by
  refine ⟨fun i => l[i.val]?.getD 0,?_⟩
  intro i x e
  have b : i < n := h ▸ (List.getElem?_eq_some_iff.mp e).choose
  simp [readAt,b,e]

theorem positive_sum (h : Admissible u z) (w : ℕ → ℝ)
    (q : Factored w 6 (shapes (m+1) z)) :
    0 ≤ weighted w (u.book.rows z) := by
  obtain ⟨v,a⟩ := as_vector (rowCount u.book z)
  have f := h.feasible a
  obtain ⟨B,hB⟩ := blocks_sum f.2 q
  apply Decomposed.nonneg
  refine ⟨(shapes (m+1) z).length,6,B,fun i => readAt v i.val,
    fun i => w i.val,f.1,?_⟩
  change subtotal w 0 (u.book.rows z) = _
  rw [subtotal_range _ _ _ _ a,rowCount]
  conv_lhs => arg 1; rw [Slice.Traces.Moments.rows]
  simp only [Nat.zero_add]
  rw [sum_range_add,hB,add_comm]
  congr 1

theorem positive_program (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (h : Admissible u z) (w : ℕ → ℝ) (q : Factored w 6 (shapes (m+1) z)) :
    0 ≤ weighted w (Code.program m r z u.book.get) := by
  rw [Code.program_eq (Wire.Space.mk hm hr pop) u.book,h.reduced]
  exact positive_sum h w q

theorem panels_eq (m r : ℕ) (z : Region) :
    panels (Wire.area m r) z = shapes (m+1) z := by
  obtain ⟨e,_⟩ := patterns (sample_eq (Wire.area m r))
  simp only [panels,shapes,singles,e]

theorem costs_eq (m r : ℕ) (z : Region) :
    costs (Wire.area m r) z = (fees (m+1) r z).toArray := by
  obtain ⟨e,t⟩ := patterns (sample_eq (Wire.area m r))
  cases z <;> simp only [costs,fees,e,t]

theorem floor_eq (m r : ℕ) (z : Region) :
    (1:ℝ)/(denominator (Wire.area m r) z:ℝ) = Floor (m+1) r z := by
  have e : (25 ≤ m+1 ∧ 24 ≤ r) = (Wire.area m r = .corner) := propext Wire.area_corner.symm
  cases z <;> simp only [Floor,Slice.floorV,e] <;> cases Wire.area m r <;> norm_num [denominator]

theorem den_pos (a : Wire.Area) (z : Region) : 0 < denominator a z := by
  cases a <;> cases z <;> decide

theorem constant_one (u : Setup n m r) (z : Region) :
    Code.coordinate m z u.book.get 0 = 1 :=
  (special u z).1

theorem lower_variance (h : Admissible u z) :
    1/(denominator (Wire.area m r) z:ℝ) ≤ Code.coordinate m z u.book.get 4 := by
  rw [floor_eq]
  exact h.floor

theorem charge_bound (h : Admissible u z) (j : ℕ) (hj : j < width z) :
    |Code.coordinate m z u.book.get j| ≤ (Score.get (costs (Wire.area m r) z) j:ℝ) := by
  rw [costs_eq,Score.get,List.getElem?_toArray]
  exact absolute h.toMeets ⟨j,hj⟩

end

#print axioms as_vector
#print axioms positive_sum
#print axioms positive_program
#print axioms panels_eq
#print axioms costs_eq
#print axioms floor_eq
#print axioms charge_bound
end Erdos1020.Dyad
