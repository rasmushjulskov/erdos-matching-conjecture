import Erdos1020General.ChordTransfer

/-! Boundary contraction for an arbitrary label weight. Taking u i = c i ^ l
and Q Y = H Y times any product of power sums gives the contraction used
in the moment system, before the division by the number of spare labels. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def charge (k r : ℕ) (G : Family n) (H : Row n → ℝ) (Z : Row n) :=
  (upWeight k r - upperTest k r G H Z) / (rate n r * lowWeight (k+1) r)

def avgSlack (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  (upWeight k r - mean r (upperTest k r G H)) / (rate n r * lowWeight (k+1) r)

def mixed (k r : ℕ) (G : Family n) (H Q : Row n → ℝ) (u : Fin n → ℝ) :=
  ip r (secondField r Q)
    (fun Z => (upWeight k r - upperTest k r G H Z) * lin u Z) / lowWeight (k+1) r

def Contraction (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop :=
  ∀ (u : Fin n → ℝ) (Q : Row n → ℝ),
    ((n-(r-1)-r:ℕ):ℝ) * JointAvg r
      (fun X Y => Q Y * (lin u X - lin u Y) * slack k r G H X) =
    JointAvg r (fun X Y => Q Y * (lin u univ - lin u Y) * slack k r G H X) -
    mean (r-1) Q * (avgSlack k r G H * ((r:ℝ) / n) * lin u univ -
        kap n r * (∑ i, u i * label k r G H i) / rate n r) + mixed k r G H Q u

theorem charge_K (hn : 2*r ≤ n) {X : Row n} (hx : X ∈ space r (Fin n)) :
    K r univ (charge k r G H) X = slack k r G H X := by
  have room : r ≤ (univ \ X).card := by
    rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp hx).2,
      card_univ,Fintype.card_fin]; omega
  unfold charge slack K
  simp only [div_eq_mul_inv,avg_mul_right,avg_sub,avg_const (powersetCard_nonempty.mpr room)]

theorem charge_product (hn : 2*r ≤ n) (W : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => W X Y * K r univ (charge k r G H) X) =
      JointAvg r (fun X Y => W X Y * slack k r G H X) :=
  avg_congr fun _ hx => avg_congr fun _ _ => congrArg (_ * ·) (charge_K hn hx)

theorem charge_mean (hr : 1 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) (k : ℕ) (u : Fin n → ℝ) :
    mean r (fun Z => charge k r G H Z * lin u Z) =
      avgSlack k r G H * ((r:ℝ) / n) * lin u univ -
        kap n r * (∑ i, u i * label k r G H i) / rate n r := by
  have av : mean r (fun Z => charge k r G H Z * lin u Z) =
      (upWeight k r * mean r (lin u) - ip r (upperTest k r G H) (lin u)) /
        (rate n r * lowWeight (k+1) r) := by
    unfold charge ip dot mean
    simp only [div_mul_eq_mul_div]
    rw [← avg_mul_left,← avg_sub,div_eq_mul_inv,← avg_mul_right]
    exact avg_congr fun _ _ => by simp only [div_eq_mul_inv, sub_mul]
  rw [av,linear_mean hn.le,arbitrary_linear hr hn,avgSlack]
  have la : ∑ i, u i * label k r G H i =
      (∑ i, u i * coeff r (upperTest k r G H) i) / lowWeight (k+1) r := by
    simp only [label,price,upperTest,← mul_div_assoc,← sum_div]
  rw [la]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem charge_mixed (hr : 2 ≤ r) (hn : r < n) (Q : Row n → ℝ) (u : Fin n → ℝ) :
    rate n r * ip r (secondField r Q) (fun Z => charge k r G H Z * lin u Z) =
      mixed k r G H Q u := by
  unfold mixed ip dot charge
  rw [← avg_mul_left,div_eq_mul_inv,← avg_mul_right]
  refine avg_congr fun X _ => ?_
  dsimp only
  have h := rate_pos hr hn
  rw [div_eq_mul_inv,mul_inv]
  field_simp

theorem contraction (hr : 2 ≤ r) (hn : 2*r ≤ n) : Contraction k r G H := by
  intro u Q
  have pos : 1 ≤ r := by omega
  have size : r < n := by omega
  have h := transferred pos hn u Q (charge k r G H)
  rw [charge_product hn (fun X Y => Q Y * (lin u X - lin u Y)),
    charge_product hn (fun _ Y => Q Y * (lin u univ - lin u Y)),
    charge_mean pos size, charge_mixed hr size] at h
  exact h

#print axioms charge_mean
#print axioms contraction
end Erdos1020.Slice
