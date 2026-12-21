import Erdos1020General.SectionProduct
import Erdos1020General.ExteriorSplit

/-! Optimize the two weighted squares. Clearing the scalar denominators
leaves a polynomial inequality for the final mixed term. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

theorem optimize {b A C K z v : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hK : 0 < K)
    (test : ∀ t : ℝ, b^2*(z+v^2) ≤ A^2*v - 2*C*t*(b*v) + C*t^2*K) :
    4*b^4*(C+K)*z ≤ A^4*K := by
  have h := test (b*v/K)
  have e : b^2*K*z ≤ A^2*K*v - b^2*(C+K)*v^2 := by
    have q : K * (A^2*v-2*C*(b*v/K)*(b*v)+C*(b*v/K)^2*K) =
        A^2*K*v-C*b^2*v^2 := by
      field_simp
      ring
    have u := mul_le_mul_of_nonneg_left h hK.le
    rw [q] at u
    linarith only [u]
  have l := mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ 4*b^2*(C+K))
  apply (mul_le_mul_iff_right₀ hK).mp
  linarith only [l,sq_nonneg (2*b^2*(C+K)*v-A^2*K)]

def Norm (k r : ℕ) (h e j2 jz : ℝ) :=
  let A := upWeight k r
  let C := 2*A-1
  let b := lowWeight (k+1) r
  let K := h+C*e
  0 ≤ C → 0 < K → 4*b^4*(C+K)*jz^2 ≤ A^4*K*j2

theorem norm (f : Frame k r M T) (p : OnLine (k+1) r G H) :
    let V := gapField r G H
    let J := D r V
    Norm k r (mean (r-1) H) (excess r G H) (ip r J J) (ip r J (prod k r G H)) := by
  intro V J hC hK
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have q := optimize b hC hK (product_norm f p.toPair hC)
  have l := Exterior.ip_cauchy r J (prod k r G H)
  have jp : 0 ≤ ip r J J := nonneg _ _
  apply le_trans (mul_le_mul_of_nonneg_left l
    (mul_nonneg (by positivity) (add_nonneg hC hK.le)))
  rw [← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right q jp

#print axioms optimize
#print axioms norm
end Erdos1020.Slice.Ordered.Sections
