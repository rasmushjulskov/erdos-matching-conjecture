import Erdos1020General.ChordTransport

/-! Separating the mean and the centered disjoint field in a boundary
contraction. We first keep the whole upper function arbitrary. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n r : ℕ}

def Transferred (n r : ℕ) : Prop :=
  ∀ (u : Fin n → ℝ) (Q f : Row n → ℝ),
    ((n-(r-1)-r:ℕ):ℝ) * JointAvg r
      (fun X Y => Q Y * (lin u X - lin u Y) * K r univ f X) =
    JointAvg r (fun X Y => Q Y * (lin u univ - lin u Y) * K r univ f X) -
    mean (r-1) Q * mean r (fun Z => f Z * lin u Z) +
    rate n r * ip r (secondField r Q) (fun Z => f Z * lin u Z)

theorem second_eq (hn : r ≤ n) (Q : Row n → ℝ) :
    secondField r Q = D r (nested (r-1) Q) := by
  ext X
  rw [D,Fintype.card_fin,ratio_one,lower_identity hn]
  rfl

theorem upper_to_lower (hr : 1 ≤ r) (hn : 2*r ≤ n) (Q f : Row n → ℝ) :
    ip (r-1) Q (K r univ f) = mean (r-1) Q * mean r f -
      rate n r * ip r (secondField r Q) f := by
  have pos : 0 < rate n r := div_pos (by positivity)
    (by exact_mod_cast (show 0 < n-r by omega))
  rw [← weighted_nested hr hn]
  unfold ip space
  rw [comm _ _ (K r univ f), dotK]
  unfold dot secondField mean
  simp only [← avg_mul_left,← avg_sub,space]
  refine avg_congr fun X _ => ?_
  field_simp
  ring

theorem transferred (hr : 1 ≤ r) (hn : 2*r ≤ n) : Transferred n r := by
  intro u Q f
  rw [transport hr hn u Q f,
    ← joint_K hr hn (fun Y => Q Y * (lin u univ - lin u Y)) f,
    upper_to_lower hr hn]
  ring

theorem arbitrary_linear (hr : 1 ≤ r) (hn : r < n) (T : Row n → ℝ) (u : Fin n → ℝ) :
    ip r T (lin u) =
    (r:ℝ) / n * mean r T * lin u univ + kap n r * ∑ i, u i * coeff r T i := by
  have size : r < Fintype.card (Fin n) := by simpa
  unfold ip mean dot space
  rw [avg_mul_lin_sum]
  simp_rw [avg_mul_coord hr size, Fintype.card_fin, mul_add, sum_add_distrib,
    ← sum_mul, lin, mul_sum]
  congr 1
  · rw [← mul_sum]; ring
  exact sum_congr rfl fun i _ => by ring

theorem linear_mean (hn : r ≤ n) (u : Fin n → ℝ) :
    mean r (lin u) = (r:ℝ) / n * lin u univ := by
  have h := avg_mul_lin_sum r (fun _ : Row n => (1:ℝ)) u
  unfold mean space lin
  simpa only [one_mul,mul_one,avg_coord (show r ≤ Fintype.card (Fin n) by simpa),
    Fintype.card_fin,← sum_mul, mul_comm,lin] using h

#print axioms transferred
#print axioms arbitrary_linear
end Erdos1020.Slice
