import Erdos1020General.CertEnvelope

/-! Conservative cost of coefficient errors. Even if a variable
will later be replaced by a lower bound, errors at this stage use
the original absolute bound, including in the constant column. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {I J R S T : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype S] [Fintype T]

def value (w : I → ℝ) (A : I → J → ℝ) (z : J → ℝ) :=
  ∑ i, w i * ∑ j, A i j * z j

def cost (w : I → Coeff R) (eps : I → J → ℝ) (B : J → ℝ) :=
  ∑ i, ∑ j, (w i).norm * B j * eps i j

def Collects (w : I → Coeff R) (A : I → J → Coeff S) (p : J → Coeff T)
    (x : R → ℝ) (y : S → ℝ) (t : T → ℝ) :=
  ∀ j, (p j).val t = ∑ i, (w i).val x * (A i j).val y

theorem collect {w : I → Coeff R} {A : I → J → Coeff S} {p : J → Coeff T}
    {x : R → ℝ} {y : S → ℝ} {t : T → ℝ} (h : Collects w A p x y t) (z : J → ℝ) :
    value (fun i => (w i).val x) (fun i j => (A i j).val y) z =
      ∑ j, (p j).val t * z j := by
  unfold value
  unfold Collects at h
  simp only [h, sum_mul, mul_assoc, mul_sum]
  exact sum_comm

theorem scalar_error {w b e z a c u : ℝ} (hw : |w| ≤ u) (hz : |z| ≤ b) (ha : |a-c| ≤ e) :
    w*(a*z) ≤ w*(c*z) + u*b*e := by
  have p := mul_le_mul hw hz (abs_nonneg _) ((abs_nonneg _).trans hw)
  have q := mul_le_mul p ha (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans p)
  rw [← abs_mul,← abs_mul] at q
  linarith only [(abs_le.mp q).2]

theorem residual {w : I → Coeff R} {A : I → J → Coeff S} {p : J → Coeff T}
    {x : R → ℝ} {y : S → ℝ} {t : T → ℝ}
    {a eps : I → J → ℝ} {z B : J → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hz : ∀ j, |z j| ≤ B j)
    (ha : ∀ i j, |a i j - (A i j).val y| ≤ eps i j) (h : Collects w A p x y t) :
    value (fun i => (w i).val x) a z ≤ (∑ j, (p j).val t * z j) + cost w eps B := by
  rw [← collect h]
  unfold value cost
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => scalar_error ((w i).val_abs hx) (hz j) (ha i j)

variable [DecidableEq J]

def ceiling (c : J) (p : J → Coeff T) (B : J → ℝ) :=
  (p c).top + ∑ j ∈ univ.erase c, B j * (p j).norm

theorem abs_cap {c : J} {z B : J → ℝ} {t : T → ℝ}
    (ht : ∀ i, |t i| ≤ 1) (hc : z c = 1) (hz : ∀ j, |z j| ≤ B j) (p : J → Coeff T) :
    (∑ j, (p j).val t * z j) ≤ ceiling c p B := by
  rw [← add_sum_erase _ _ (mem_univ c),hc,mul_one]
  exact add_le_add ((p c).val_upper ht) (sum_le_sum fun j _ => (p j).scaled_val ht (hz j))

def shift (c v : J) (p : J → Coeff T) (l : ℝ) (j : J) :=
  if j = c then (p c).mix (p v) l else if j = v then Coeff.zero T else p j

theorem shifted_value {c v : J} {z : J → ℝ} {t : T → ℝ} {l : ℝ}
    (ne : v ≠ c) (hc : z c = 1) (p : J → Coeff T) :
    (∑ j, (shift c v p l j).val t * z j) =
      (∑ j, (p j).val t * z j) + (p v).val t * (l - z v) := by
  have mem : v ∈ (univ : Finset J).erase c := mem_erase.mpr ⟨ne,mem_univ _⟩
  have rest :
      (∑ j ∈ (univ.erase c).erase v, (shift c v p l j).val t * z j) =
      ∑ j ∈ (univ.erase c).erase v, (p j).val t * z j := by
    refine sum_congr rfl fun j hj => ?_
    have e := mem_erase.mp hj
    simp [shift,e.1,(mem_erase.mp e.2).1]
  rw [← add_sum_erase _ _ (mem_univ c),← add_sum_erase _ (fun j => (p j).val t * z j)
    (mem_univ c),← add_sum_erase _ _ mem,
    ← add_sum_erase _ (fun j => (p j).val t * z j) mem,rest]
  simp only [shift,ne,↓reduceIte,Coeff.mix_val,Coeff.zero_val,hc]
  ring

theorem shifted_cap {c v : J} {z B : J → ℝ} {t : T → ℝ} {l : ℝ} {p : J → Coeff T}
    (ne : v ≠ c) (ht : ∀ i, |t i| ≤ 1) (hc : z c = 1) (hz : ∀ j, |z j| ≤ B j)
    (hl : l ≤ z v) (neg : (p v).top ≤ 0) :
    (∑ j, (p j).val t * z j) ≤ ceiling c (shift c v p l) B := by
  apply le_trans _ (abs_cap ht hc hz _)
  rw [shifted_value ne hc]
  exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (((p v).val_upper ht).trans neg) (sub_nonpos.mpr hl))

#print axioms residual
#print axioms shifted_cap
end Erdos1020.Slice.Certificate
