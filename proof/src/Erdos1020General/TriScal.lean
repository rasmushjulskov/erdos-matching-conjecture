import Erdos1020General.TriMaster
import Erdos1020General.TriWeights

/-! The scalars of one degree as functions of `x = 1/r`. -/

noncomputable section
namespace Erdos1020.Tri
variable {r d : ℕ}

theorem rho_zero (r : ℕ) : rho r 0 = 1 := by simp [rho]
theorem rho_succ (hd : d + 1 ≤ r) :
    rho r (d+1) = - rho r d * ((r - d) / (2*r-1-d)) := by
  have a := Nat.choose_succ_right_eq r d
  have b := Nat.choose_succ_right_eq (2*r-1) d
  have p1 : ((2*r-1).choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have p2 : ((2*r-1).choose (d+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have a' : (r.choose (d+1) : ℝ) * (d+1) = r.choose d * (r-d) := by
    have : ((r - d : ℕ) : ℝ) = r - d := by rw [Nat.cast_sub (by omega)]
    rw [← this]; exact_mod_cast a
  have b' : ((2*r-1).choose (d+1) : ℝ) * (d+1) = (2*r-1).choose d * (2*r-1-d) := by
    have : ((2*r-1 - d : ℕ) : ℝ) = 2*r-1 - d := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast b
  have q : (0:ℝ) < 2*r-1-d := by
    have : (d:ℝ) + 1 ≤ r := by exact_mod_cast hd
    have : (0:ℝ) ≤ d := by positivity
    linarith
  have q1 : (0:ℝ) < (d:ℝ)+1 := by positivity
  have e1 : (r.choose (d+1) : ℝ) = r.choose d * (r-d) / (d+1) := by field_simp; linarith
  have e2 : ((2*r-1).choose (d+1) : ℝ) = (2*r-1).choose d * (2*r-1-d) / (d+1) := by field_simp; linarith
  unfold rho
  rw [e1, e2, pow_succ]
  field_simp

section
variable (hr : 1 ≤ r) {x : ℝ} (hx : x = 1/r)
include hr hx
theorem rx : (r:ℝ) = 1/x ∧ 0 < x ∧ x ≤ 1 := by
  have p : (1:ℝ) ≤ r := by exact_mod_cast hr
  have p' : (0:ℝ) < r := by linarith
  subst hx
  exact ⟨by field_simp, by positivity, by rw [div_le_one p']; exact p⟩
theorem del_x : del r d = (1 - d*x) * (1 - d*x/2) := by
  obtain ⟨e, p, -⟩ := rx hr hx
  unfold del; rw [e]; field_simp
theorem rho_x (hd : d + 1 ≤ r) : rho r (d+1) = - rho r d * ((1 - d*x) / (2 - (d+1)*x)) := by
  obtain ⟨e, p, -⟩ := rx hr hx
  have q : (0:ℝ) < 2*r-1-d := by
    have : (d:ℝ) + 1 ≤ r := by exact_mod_cast hd
    have : (0:ℝ) ≤ d := by positivity
    linarith
  rw [rho_succ hd]
  congr 1
  have a : (1 - d*x) / (2 - (d+1)*x) = ((r - d)*x) / ((2*r-1-d)*x) := by
    congr 1 <;> rw [e] <;> field_simp <;> ring
  rw [a, mul_div_mul_right _ _ p.ne']
theorem sig_x : sig r d = (2 * del r d - x) / (2 - x) := by
  obtain ⟨e, p, p1⟩ := rx hr hx
  have a : (2 * del r d - x) / (2 - x) = ((2*r*del r d - 1) * x) / ((2*r-1) * x) := by
    congr 1 <;> rw [e] <;> field_simp
  rw [a, mul_div_mul_right _ _ p.ne']; rfl
theorem mu_x : mu r = (1 - x) / (1 + x) := by
  obtain ⟨e, p, p1⟩ := rx hr hx
  have a : (1 - x) / (1 + x) = ((r-1) * x) / ((r+1) * x) := by
    congr 1 <;> rw [e] <;> field_simp
  rw [a, mul_div_mul_right _ _ p.ne']; rfl
theorem xi_x : xi r d = (x + sig r d) / (1 + x) := by
  obtain ⟨e, p, p1⟩ := rx hr hx
  have a : (x + sig r d) / (1 + x) = ((1 + r * sig r d) * x) / ((r+1) * x) := by
    congr 1 <;> rw [e] <;> field_simp
  rw [a, mul_div_mul_right _ _ p.ne']; rfl
theorem mm_x (b : bet r d ≠ 0) : mm r d = 1 - 2*x / ((1+x) * bet r d) := by
  obtain ⟨e, p, p1⟩ := rx hr hx
  unfold mm; congr 1
  have a : 2*x / ((1+x) * bet r d) = (2*x) / (((r+1) * bet r d) * x) := by
    congr 1; rw [e]; field_simp
  rw [a, mul_div_mul_right _ _ p.ne']
theorem bq_x (b : bet r d ≠ 0) : bq r d = x / (bet r d * (2 - x)) := by
  obtain ⟨e, p, p1⟩ := rx hr hx
  have q : (2:ℝ) - x ≠ 0 := by linarith
  have k : (1 + (r-1) * sig r d) / r - del r d = x * bet r d / (2 - x) := by
    rw [sig_x hr hx, e]; unfold bet; field_simp; ring
  unfold bq; rw [k]; field_simp
theorem bs_x (b : bet r d ≠ 0) : bs r d = x * (1-x) / ((1+x) * (2 - x) * bet r d) := by
  obtain ⟨e, p, p1⟩ := rx hr hx
  have q : (2:ℝ) - x ≠ 0 := by linarith
  have q' : (1:ℝ) + x ≠ 0 := by linarith
  have k : (1 + r * sig r d) / (r+1) - del r d = x * (1-x) * bet r d / ((1+x) * (2 - x)) := by
    rw [show (1 + r * sig r d) / (r+1) = xi r d from rfl, xi_x hr hx, sig_x hr hx]
    unfold bet; field_simp; ring
  unfold bs; rw [k]; field_simp
theorem kap_x : (2*r-1)/(3*r-1) * del r d = (2 - x)/(3 - x) * del r d := by
  obtain ⟨e, p, p1⟩ := rx hr hx
  have a : (2 - x) / (3 - x) = ((2*r-1) * x) / ((3*r-1) * x) := by
    congr 1 <;> rw [e] <;> field_simp
  rw [a, mul_div_mul_right _ _ p.ne']
end
#print axioms bs_x
end Erdos1020.Tri
