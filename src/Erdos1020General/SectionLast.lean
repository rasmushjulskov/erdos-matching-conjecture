import Erdos1020General.SectionCancel

/-! The strengthened lower bound before applying the spectral comparison
on the full population. Only the relative last degree is left free. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def side (n k r : ℕ) (g h p w : ℝ) :=
  let A := upWeight k r
  let h0 := factor k r*h - 1/(k:ℝ)*R r*p
  A*h - theta k r*h^2 +
    (A*(1-1/(k:ℝ)/lowWeight k r)*p - beta k r*(p*h0 - w*floorC n k r g h0 p)) /
      factor k r

theorem factor_pos (k r : ℕ) : 0 < factor k r := by
  unfold factor R
  positivity

theorem last_lower (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    let W := nested (r-1) H
    let h := mean (r-1) H
    1/(k:ℝ) * (side n k r (mean r (ind G)) h (lastMean r a H) w +
      theta k r * (h^2 - ip r W (K r univ W))) ≤
    den n k r * ip r W (slack k r G H) := by
  have b := balance hk (by omega) pop ha ls p
  have l := weighted hk hr pop ha ls p hw hw'
  have e : factor k r * mean (r-1) H - 1/(k:ℝ)*R r*lastMean r a H = offMean r a H := by
    rw [split_avg a hk (by omega) pop,add_sub_cancel_right]
  have pos := factor_pos k r
  have add := mul_le_mul_of_nonneg_left l
    (mul_nonneg (by positivity : 0 ≤ 1/(k:ℝ)) (beta_nonneg hk (by omega : 2 ≤ r)))
  dsimp only [side]
  rw [e]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_left_comm (factor k r) (1/(k:ℝ)),mul_add (factor k r),mul_add (factor k r),
    mul_div_cancel₀ _ pos.ne']
  unfold cross at add
  dsimp only at b
  linarith only [b,add]

theorem exists_final (h : 0 < n) : ∃ a : Fin n, Final a := by
  refine ⟨⟨n-1,by omega⟩,?_⟩
  intro i hi
  exact lt_of_le_of_ne (by rw [Fin.le_def]; simp only; omega) hi

theorem lower (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    let W := nested (r-1) H
    let h := mean (r-1) H
    ∃ z, 0 ≤ z ∧ z ≤ h ∧ ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      1/(k:ℝ) * (side n k r (mean r (ind G)) h z w +
        theta k r * (h^2 - ip r W (K r univ W))) ≤
      den n k r * ip r W (slack k r G H) := by
  have hn := (off_size hk (by omega) pop).2.1
  obtain ⟨a,ha⟩ := exists_final (by omega : 0 < n)
  have l := last_le hk (by omega) pop ha p
  exact ⟨lastMean r a H,l.1,l.2.1,fun _ hw hw' => last_lower hk hr pop ha ls p hw hw'⟩

#print axioms last_lower
#print axioms lower
end Erdos1020.Slice.Ordered.Sections
