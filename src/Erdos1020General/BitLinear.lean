import Erdos1020General.BitProducts

/-! Spectral entries involving an affine feature are its covariances.
The projection of the blend fixes the raw moments with one local power. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {G : Family n} {H f g : Row n → ℝ} {M T : Row n}

theorem gram_right (hr : 1 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    linearGram r f g = ip r (linPart r f) g := by
  rw [scalar_gram hr hn]
  unfold linPart
  have a : ip r (lin (coeff r f)) g = ip r g (lin (coeff r f)) := comm _ _ _
  rw [a,arbitrary_linear hr hn,lin,sum_coeff,mul_zero,zero_add]

theorem gram_lin (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (u : Fin n → ℝ) :
    linearGram r f (lin u) = cov r f (lin u) := by
  have a := ((van_rest hr (show r < Fintype.card (Fin n) by simpa) f).lin_mul u).mean (by decide)
  rw [gram_right hr hn,cov]
  unfold rest at a
  simp only [sub_mul,avg_sub,avg_mul_left] at a
  unfold ip dot mean space
  unfold mean space at a
  linarith only [a]

theorem disjoint_lin (hr : 1 ≤ r) (hn : 2*r ≤ n) (f : Row n → ℝ) (u : Fin n → ℝ) :
    ip r (D r f) (lin u) = cov r f (lin u) := by
  have a := ((van_Drest hr (show 2*r ≤ Fintype.card (Fin n) by simpa) f).lin_mul u).mean (by decide)
  rw [← gram_lin hr (by omega),gram_right hr (by omega)]
  unfold Drest at a
  simp only [sub_zero,sub_mul,avg_sub,sub_eq_zero] at a
  exact a

theorem Frame.gram_test (p : Frame m r M T) (G : Family n) (H f : Row n → ℝ) :
    linearGram r (upperTest m r G H) f =
      lowWeight (m+1) r * cov r f (lin (label m r G H)) := by
  have h := p.hr
  have e : mean r (lin (label m r G H)) = 0 := by
    rw [linear_mean p.within.le,lin,label_zero,mul_zero]
  rw [gram_right (by omega) p.within,cov,e,mul_zero,sub_zero]
  have z : linPart r (upperTest m r G H) =
      fun X => lowWeight (m+1) r * lin (label m r G H) X :=
    funext (label_lin p.hm (by omega) _ _)
  rw [z,ip,scale,ip,comm _ f]

theorem Frame.raw_power (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (j : ℕ) :
    let c := label m r G H
    ip r (upperTest m r G H) (power c j) =
      mean r (upperTest m r G H)*inflation n r*powMass (kap n r) univ c j +
      lowWeight (m+1) r*powMass (kap n r) univ c (j+1) := by
  have h := p.hr
  have hm := p.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  intro c
  change ip r (upperTest m r G H) (lin (fun i => c i^j)) = _
  rw [arbitrary_linear (by omega) p.within,lin,powMass,powMass]
  have e (i) : coeff r (upperTest m r G H) i = lowWeight (m+1) r*c i :=
    (mul_div_cancel₀ _ b.ne').symm
  simp_rw [e,mul_left_comm _ (lowWeight (m+1) r),← mul_sum,pow_succ,
    ← inflate_kap (show 1 ≤ r by omega) p.within]
  ring

theorem Frame.raw_gain (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (j : ℕ) :
    let c := label m r G H
    ip r (ind G) (power c j) =
      (mean r (upperTest m r G H)*inflation n r*powMass (kap n r) univ c j +
        lowWeight (m+1) r*powMass (kap n r) univ c (j+1) -
        lowWeight m r * ip r (nested (r-1) H) (power c j))/upWeight m r := by
  have h := p.hr
  intro c
  rw [← p.raw_power G H j,eq_div_iff (up_pos p.hm (by omega : 2 ≤ r)).ne']
  unfold upperTest blend ip dot
  simp only [add_mul,mul_assoc,avg_add,avg_mul_left]
  ring

#print axioms gram_right
#print axioms gram_lin
#print axioms disjoint_lin
#print axioms Frame.gram_test
#print axioms Frame.raw_power
#print axioms Frame.raw_gain
end Erdos1020.Slice.Traces
