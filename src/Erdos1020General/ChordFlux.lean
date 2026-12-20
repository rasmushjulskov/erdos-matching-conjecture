import Erdos1020General.ChordContraction

/-! The boundary moment at parameter r is exactly the total signed
flux. Monotonicity makes its symmetrization nonnegative. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H U : Row n → ℝ} {c : Fin n → ℝ}

def moment (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (a : ℝ) :=
  JointAvg r (fun X Y => H Y * (lin c X - a * (lin c X - lin c Y)) * U X)

def deleted (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) :=
  JointAvg r (fun X Y => H Y * (lin c X - lin c Y) * U X)

def variance (r : ℕ) (c : Fin n → ℝ) := kap n r * ∑ i, c i ^ 2

theorem variance_eq (hr : 1 ≤ r) (hn : r < n) (hc : ∑ i, c i = 0) :
    variance r c = mean r (fun X => lin c X ^ 2) := by
  simpa only [variance, mean, space, Fintype.card_fin] using
    (avg_lin_sq hr (show r < Fintype.card (Fin n) by simpa) hc).symm

theorem delete_avg {X : Row n} (hr : 1 ≤ r) (hx : X.card = r) (q : Row n → ℝ) :
    avg (layer (r-1) X) q = (∑ i ∈ X, q (X.erase i)) / r := by
  rw [← complement (show 1+(r-1) = X.card by omega),layer,powersetCard_one,avg,
    card_map,hx,sum_map]
  simp [sdiff_singleton_eq_erase]

theorem flux_eq (hr : 1 ≤ r) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) :
    moment r H c U r = avg (space r (Fin n)) fun X =>
        (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j) / r := by
  refine avg_congr fun X hx => ?_
  have h := (mem_powersetCard.mp hx).2
  rw [delete_avg hr h]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have e : lin c X - lin c (X.erase i) = c i := by
    unfold lin
    rw [sum_erase_eq_sub hi]
    ring
  dsimp only
  rw [e]
  unfold flux lin
  rw [← mul_sum, ← mul_sum, sum_sub_distrib,sum_const,nsmul_eq_mul,h]
  ring

theorem Pair.moment_nonneg (p : Pair k r G H) (hr : 1 ≤ r)
    (hc : Antitone c) (hu : ∀ X ∈ G, 0 ≤ U X) :
    0 ≤ moment r H c U r := by
  rw [flux_eq hr]
  refine div_nonneg (sum_nonneg fun X _ => div_nonneg ?_ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  rw [symmetrize X (fun i j => U X * flux H c X i j)]
  refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
  rw [← mul_add, mul_div_assoc]
  exact p.with_field hc hu hi hj

theorem moment_affine (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (a : ℝ) :
    moment r H c U a = moment r H c U 0 - a * deleted r H c U := by
  unfold moment deleted JointAvg
  simp only [← avg_mul_left,← avg_sub]
  exact avg_congr fun _ _ => avg_congr fun _ _ => by ring

theorem neg_lower (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ)
    (hc : ∑ i, c i = 0) :
    JointAvg r (fun X Y => H Y * (lin c univ - lin c Y) * U X) =
      deleted r H c U - moment r H c U 0 := by
  unfold moment deleted JointAvg
  rw [← avg_sub]
  refine avg_congr fun _ _ => ?_
  rw [← avg_sub]
  refine avg_congr fun _ _ => ?_
  dsimp only
  rw [show lin c univ = 0 from hc]
  ring

#print axioms Pair.moment_nonneg
#print axioms moment_affine
end Erdos1020.Slice
