import Erdos1020General.DyadInputs

/-! Correctness of the product recurrences on both families of reciprocal strips. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice Slice.Parameters

namespace Make

variable {g : Grid} {t : Site g} {a b c D E : Ball} {z : ℝ} {m r : ℕ}

theorem ok_product {f : ℕ → Ball} {h : ℕ → ℝ} (p : ∀ i, Contains t (f i) (h i)) (n : ℕ) :
    Contains t (product g f n) (∏ i ∈ range n, h i) := by
  induction n with
  | zero => rw [prod_range_zero]; exact ok_one t
  | succ n ih => rw [prod_range_succ]; exact ih.product (p n)

theorem ok_varying (h : Contains t a x) (r : ℕ) :
    Contains t (varying g a r) (varyingRows x r) := by
  unfold varying varyingRows
  apply ok_product
  intro i
  rw [one_div]
  exact (ok_one t).sub (((Contains.literal t r).add (multiple h i)).inverse)

theorem ok_other (h : Contains t a y) (m : ℕ) :
    Contains t (other g a m) (varyingRank m y) := by
  unfold other varyingRank
  apply ok_product
  intro i
  rw [one_div]
  have e : Contains t (a.times ((i:ℤ)+1)) (((i:ℝ)+1)*y) := by
    simpa only [Nat.cast_add,Nat.cast_one] using multiple h (i+1)
  exact (ok_one t).sub (((Contains.literal t m).sub e).inverse)

theorem ok_delta (h : Contains t a x) (r i : ℕ) :
    Contains t (delta g a r i) (quotient x r i) := by
  induction i with
  | zero => exact ok_zero _
  | succ i ih =>
    have u := (Contains.literal t r).add (multiple h i)
    have f := (Contains.literal t i).div
      ((u.sub (ok_one t)).product (u.sub (multiple h r)))
    exact ih.add (((ok_one t).add ((square h).product ih)).product f)

theorem ok_horizontal (h : Contains t a x) (r : ℕ) :
    Represents t (horizontal g a r) (pairAtX x r) := by
  have p := ok_varying h r
  have q := ok_delta h r r
  exact ok_pack h (ok_reci t r) p
    (p.product ((ok_one t).add ((square h).product q))) (p.product q)

theorem ok_vertical (h : Contains t a y) (m : ℕ) :
    Represents t (vertical g a m) (pairAtY y m) := by
  have p := ok_weight h (ok_other h (m+1))
  have q := ok_weight h (ok_other h m)
  exact ⟨p,q,(q.sub p).product ((Contains.literal t m).sub h)⟩

theorem ok_lineX (hm : 2 ≤ m) (hr : 3 ≤ r) (h : Contains t a (reciprocal m)) :
    Covers t (lineX g a r) (Symbolic.target (exactInputs m r)) := by
  rw [← lineX_eq hm hr]
  exact ok_join h (ok_reci t r) (ok_horizontal h r) (ok_horizontal h (r-1))

theorem ok_lineY (hm : 2 ≤ m) (hr : 3 ≤ r) (h : Contains t a (reciprocal r)) :
    Covers t (lineY g a m) (Symbolic.target (exactInputs m r)) := by
  rw [← lineY_eq hm hr]
  exact ok_join (ok_reci t m) h (ok_vertical h m) (ok_vertical (ok_prev h) m)

end Make

#print axioms Make.ok_varying
#print axioms Make.ok_other
#print axioms Make.ok_delta
#print axioms Make.ok_horizontal
#print axioms Make.ok_vertical
#print axioms Make.ok_lineX
#print axioms Make.ok_lineY
end Erdos1020.Dyad
