import Erdos1020General.MarkMeans

/-! Label powers, centered powers, and support constraints. The mass
is kept explicit so that exponent zero can use a separate scaling. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {S M T : Row n} {c : Fin n → ℝ} {a z w : ℝ} {ι : Type*} [Fintype ι]

def powMass (w : ℝ) (S : Row n) (c : Fin n → ℝ) (d : ℕ) :=
  w * ∑ i ∈ S, c i ^ d

def moved (c : Fin n → ℝ) (b : ℝ) (i : Fin n) := c i - b

theorem mass_zero (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    powMass w S c 0 = w*S.card := by simp [powMass]

theorem mass_one (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    powMass w S c 1 = w*S.card*avg S c := by
  simp only [powMass,pow_one,K5M2.sum_eq_card_mul_avg,mul_assoc]

theorem pow_join (p : Frame m r M T) (w : ℝ) (c : Fin n → ℝ) (d : ℕ) :
    powMass w univ c d = powMass w M c d + powMass w T c d := by
  rw [powMass,← p.all,sum_union p.order.disjoint,mul_add]
  rfl

theorem pow_gram (hw : 0 ≤ w) (S : Row n) (c : Fin n → ℝ) (d : ι → ℕ) :
    Positive (fun i j => powMass w S c (d i+d j)) := by
  have h := label_gram (S := S) (w := fun _ => w) (fun _ _ => hw) (fun i x => c x ^ d i)
  unfold labelGram at h
  simpa only [powMass,pow_add,← mul_sum] using h

theorem pow_interval (hw : 0 ≤ w) (lo : ∀ i ∈ S, a ≤ c i) (hi : ∀ i ∈ S, c i ≤ z)
    (d : ι → ℕ) :
    Positive (fun i j => (z+a)*powMass w S c (d i+d j+1) -
      powMass w S c (d i+d j+2) - z*a*powMass w S c (d i+d j)) := by
  have h := label_gram (S := S) (w := fun x => w*((c x-a)*(z-c x)))
    (fun x hx => mul_nonneg hw (mul_nonneg (sub_nonneg.mpr (lo _ hx))
      (sub_nonneg.mpr (hi _ hx)))) (fun i x => c x ^ d i)
  refine Eq.mp (congrArg Positive ?_) h
  ext i j
  unfold labelGram powMass
  simp only [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by simp only [pow_add]; ring

theorem pow_endpoints (hw : 0 ≤ w) (lo : ∀ i ∈ S, a ≤ c i) (hi : ∀ i ∈ S, c i ≤ z)
    (d : ι → ℕ) :
    Positive (fun i j => z*powMass w S c (d i+d j) - powMass w S c (d i+d j+1)) ∧
    Positive (fun i j => powMass w S c (d i+d j+1) - a*powMass w S c (d i+d j)) := by
  have h := label_gram (S := S) (w := fun x => w*(z-c x))
    (fun x hx => mul_nonneg hw (sub_nonneg.mpr (hi _ hx))) (fun i x => c x ^ d i)
  have g := label_gram (S := S) (w := fun x => w*(c x-a))
    (fun x hx => mul_nonneg hw (sub_nonneg.mpr (lo _ hx))) (fun i x => c x ^ d i)
  refine ⟨Eq.mp (congrArg Positive ?_) h,Eq.mp (congrArg Positive ?_) g⟩ <;>
    ext i j <;> unfold labelGram powMass <;> simp only [mul_sum,← sum_sub_distrib] <;>
    exact sum_congr rfl fun x _ => by simp only [pow_add]; ring

theorem moved_two (w : ℝ) (S : Row n) (c : Fin n → ℝ) (b : ℝ) :
    powMass w S (moved c b) 2 =
      powMass w S c 2 - 2*b*powMass w S c 1 + w*S.card*b^2 := by
  simp only [powMass,moved,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    _root_.pow_one,mul_right_comm (2:ℝ) _ b,← mul_sum]
  ring

theorem centered_two (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    powMass w S (moved c (avg S c)) 2 = powMass w S c 2 - w*S.card*(avg S c)^2 := by
  rw [moved_two,mass_one]
  ring

theorem centered_three (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    let b := avg S c
    powMass w S (moved c b) 3 =
      powMass w S c 3 - 3*b*powMass w S c 2 + 2*b^2*powMass w S c 1 := by
  have e (i) : moved c (avg S c) i ^ 3 =
      c i^3 - 3*avg S c*c i^2 + 3*(avg S c)^2*c i - (avg S c)^3 := by unfold moved; ring
  dsimp only
  simp only [powMass,e,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    _root_.pow_one,← mul_sum]
  rw [K5M2.sum_eq_card_mul_avg S c]
  ring

theorem centered_four (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    let b := avg S c
    powMass w S (moved c b) 4 = powMass w S c 4 - 4*b*powMass w S c 3 +
      6*b^2*powMass w S c 2 - 3*b^3*powMass w S c 1 := by
  have e (i) : moved c (avg S c) i ^ 4 =
      c i^4 - 4*avg S c*c i^3 + 6*(avg S c)^2*c i^2 - 4*(avg S c)^3*c i +
      (avg S c)^4 := by unfold moved; ring
  dsimp only
  simp only [powMass,e,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    _root_.pow_one,← mul_sum]
  rw [K5M2.sum_eq_card_mul_avg S c]
  ring

#print axioms pow_gram
#print axioms pow_interval
#print axioms pow_endpoints
#print axioms centered_two
#print axioms centered_three
#print axioms centered_four
end Erdos1020.Slice.Traces
