import Erdos1020General.SectionGain

/-! One mixed-moment inequality on the full slice. This is the lower
half of the scalar comparison, with the squared gap norm still present. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def xi (k r : ℕ) := 1/(k:ℝ)*theta k r

def Lower (n k r : ℕ) (g h p w e u M P j2 : ℝ) :=
  let c := lo r (n-r)
  let A := upWeight k r
  let b := lowWeight (k+1) r
  gap k r / b * side n k r g h p w - xi k r*u*(h-A*e) +
    xi k r * (A^2 / b) * ((j2-c*(1-e)*(e-saving k r h))/(1-c)) ≤
  (1-xi k r)*M + xi k r*A*P

theorem lower_scale {x d y b u A h e M P theta F J : ℝ}
    (hy : 0 < y) (hb : 0 < b) (ed : x/y = d)
    (test : x * (F + theta * (y*(b*(M-A*P-u*(h-A*e))+A^2*J))) ≤ y*b*M) :
    d/b*F - x*theta*u*(h-A*e) + x*theta*(A^2/b)*J ≤ (1-x*theta)*M+x*theta*A*P := by
  apply (mul_le_mul_iff_right₀ (mul_pos hy hb)).mp
  rw [← ed]
  field_simp
  linarith only [test]

theorem whole (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : OnLine (k+1) r G H) :
    let W := nested (r-1) H
    let V := gapField r G H
    let U := slack k r G H
    let h := mean (r-1) H
    ∃ z, 0 ≤ z ∧ z ≤ h ∧ ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      Lower n k r (mean r (ind G)) h z w (excess r G H) (avgSlack k r G H)
        (ip r W U) (ip r V U) (ip r (D r V) (D r V)) := by
  have hn := (off_size hk (by omega) pop).2.1
  obtain ⟨z,hz,le,l⟩ := lower hk hr pop ls p.toPair
  refine ⟨z,hz,le,fun w hw hw' => ?_⟩
  have sub := mul_le_mul_of_nonneg_left (W_paid hk hr pop p) (theta_pos hk hr)
  exact lower_scale (rate_pos (by omega) hn)
    (low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)) (inverse_rate hk (by omega) pop)
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl sub) (x_pos hk).le).trans (l w hw hw'))

#print axioms lower_scale
#print axioms whole
end Erdos1020.Slice.Ordered.Sections
