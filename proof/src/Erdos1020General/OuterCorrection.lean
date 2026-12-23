import Erdos1020General.OuterNet
import Erdos1020General.OuterRange

/-! The linear cross term from the difference of the two fields. Complete the square pointwise against the loss on positive mark counts. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {q : ℕ} {f g b d : Row n → ℝ} {a T₀ F ξ v : ℝ}

theorem pull_dec (e : Fin q ↪o Fin n) (h : Decreasing f) : Decreasing (pull e.toEmbedding f) := by
  intro X i j hij hj hi
  unfold pull
  rw [map_insert,map_erase]
  exact h _ _ _ (e.strictMono hij) (mem_map.mpr ⟨j,hj,rfl⟩) (by simpa using hi)

theorem cross_dec (hr : 2 ≤ r) (hn : r < n) (hf : Decreasing f) (hg : Decreasing g) :
    0 ≤ linearGram r f (nested (r-1) g) := by
  have pos : 0 < r := by omega
  have size : r < Fintype.card (Fin n) := by simpa
  have l := coeff_antitone pos size (hf.mono r)
  have z := coeff_antitone pos size (hg.lift hr)
  have prod := (l.monovary z).sum_mul_sum_le_card_mul_sum
  rw [sum_coeff,zero_mul] at prod
  have cp : (0 : ℝ) < Fintype.card (Fin n) := by exact_mod_cast pos.trans size
  have w := nonneg_of_mul_nonneg_right prod cp
  rw [Exterior.gram_eq pos hn,ip,comm]
  unfold dot space linPart
  rw [avg_mul_lin pos size _ (sum_coeff _ _)]
  exact mul_nonneg (kap_pos_nat pos size).le w

theorem point_square {a : ℝ} (pos : 0 < a) (z y : ℝ) :
    -(a*z^2)-z*y ≤ y^2/(4*a) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (2*a*z+y)]

theorem square_charge (pos : 0 < T₀) (h : ∀ X ∈ space r (Fin n), 0 ≤ b X ∧ b X ≤ ξ)
    (u : mean r b ≤ v) (p : 0 ≤ ξ) (g : Row n → ℝ) :
    -(T₀*ip r g g)-ip r g b ≤ ξ*v/(4*T₀) := by
  have z : (avg (space r (Fin n)) fun X => -(T₀*g X^2)-g X*b X) ≤
      avg (space r (Fin n)) (fun X => ξ*b X/(4*T₀)) := by
    refine avg_mono fun X hx => ?_
    have a := point_square pos (g X) (b X)
    exact a.trans (div_le_div_of_nonneg_right
      (by rw [sq]; exact mul_le_mul_of_nonneg_right (h _ hx).2 (h _ hx).1) (by positivity))
  simp only [← neg_mul,avg_sub,avg_mul_left,price_div,sq] at z
  rw [neg_mul] at z
  exact z.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u p) (by positivity))

theorem correction (hr : 2 ≤ r) (hn : r < n) (hf : Decreasing f) (hg : Decreasing g)
    (pos : 0 < T₀) (lo : 0 ≤ F) (p : 0 ≤ ξ)
    (h : ∀ X ∈ space r (Fin n), 0 ≤ b X ∧ b X ≤ ξ) (u : mean r b ≤ v)
    (e : ∀ X ∈ space r (Fin n), d X = ξ-(T₀*f X+F*nested (r-1) g X)-b X) :
    linearGram r f d ≤ ξ*v/(4*T₀) := by
  have t : 1 ≤ r := by omega
  have size : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have l := cross_dec hr hn hf hg
  rw [Exterior.gram_eq t hn] at l ⊢
  have m : avg (space r (Fin n)) (linPart r f) = 0 := avg_lin size (sum_coeff _ _)
  have w : ip r (linPart r f) d =
      -(T₀*ip r (linPart r f) f) - F*ip r (linPart r f) (nested (r-1) g)-ip r (linPart r f) b := by
    have z : ip r (linPart r f) d = avg (space r (Fin n)) (fun X =>
        ξ*linPart r f X-(T₀*(linPart r f X*f X)+F*(linPart r f X*nested (r-1) g X))-linPart r f X*b X) := by
      refine avg_congr fun X hx => ?_
      rw [e X hx]
      ring
    rw [z,avg_sub,avg_sub,avg_add,avg_mul_left,avg_mul_left,avg_mul_left,m,mul_zero]
    unfold ip dot
    ring
  rw [w,← Exterior.gram_eq t hn,linearGram]
  exact le_trans (by linarith only [mul_nonneg lo l]) (square_charge pos h u p (linPart r f))

#print axioms pull_dec
#print axioms cross_dec
#print axioms square_charge
#print axioms correction
end Erdos1020.Slice.Traces.Outer
