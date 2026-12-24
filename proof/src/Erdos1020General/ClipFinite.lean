import Erdos1020General.ClipInsertion

/-! A finite-slice clipped-tail inequality with its exact finite population correction. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Clip

variable {ι : Type*} {S : Finset ι} {q h x z v : ℝ} {n r : ℕ} {a : Fin n → ℝ}

def correction (n r : ℕ) := ((r-1:ℕ):ℝ) / ((r:ℝ)*B n r)
def charge (c Q δ x : ℝ) := x * excess Q (x+δ) + c * x^2 * ramp Q (x+δ)

theorem remaining (hr : 2 ≤ r) {X : Row n} (hx : X ∈ space r (Fin n)) (a : Fin n → ℝ) :
    avg (layer (r-1) X) (lin a) = ((r-1:ℕ):ℝ)/r * lin a X := by
  have sz := (mem_powersetCard.mp hx).2
  rw [delete_avg (by omega) sz]
  have e : (∑ i ∈ X, lin a (X.erase i)) = ∑ i ∈ X, (lin a X-a i) :=
    sum_congr rfl fun i hi => sum_erase_eq_sub hi
  rw [e,sum_sub_distrib,sum_const,nsmul_eq_mul,sz,Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one,lin]
  ring

theorem jump_mean (hr : 2 ≤ r) (hn : r < n) {X : Row n} (hx : X ∈ space r (Fin n))
    (a : Fin n → ℝ) :
    avg (layer (r-1) X) (jump r a X) = ell n r / r * lin a X := by
  have non : (layer (r-1) X).Nonempty :=
    powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hx).2]; omega)
  unfold jump
  simp only [div_eq_mul_inv,avg_add,avg_sub,avg_mul_right,avg_const non,remaining hr hx,
    ell_eq hr hn]
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  have p : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  field_simp
  ring

theorem debit_lower (δ : ℝ) (hr : 2 ≤ r) (hn : r < n) {X : Row n} (hx : X ∈ space r (Fin n))
    (a : Fin n → ℝ) {Q : ℝ} (pos : 0 < Q) :
    charge (correction n r) Q δ (lin a X) ≤ avg (layer (r-1) X) (debit r a Q δ X) := by
  have p : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have he := ell_pos hr hn
  have b := bpos hn
  have t := tpos hr
  have non : (layer (r-1) X).Nonempty :=
    powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hx).2]; omega)
  have s := square non (lin a)
  rw [remaining hr hx] at s
  unfold debit
  rw [avg_add,avg_mul_left,avg_mul_right,jump_mean hr hn hx,
    avg_mul_left,avg_mul_right]
  refine le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s (ramp_nonneg pos _))
      (by positivity)) _)
  apply le_of_eq
  unfold charge correction
  field_simp

theorem slice_mass (δ : ℝ) (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hq : 0 < q) (h : ∀ i, a i ≤ q) :
    mean r (fun X => charge (correction n r) (ell n r*q) δ (lin a X)) ≤
      mass r a * mean r (fun X => ramp (ell n r*q) (lin a X + δ)) := by
  apply le_trans _ (debit_upper δ hr hn ha hq h)
  exact avg_mono fun _ hx => debit_lower δ hr hn hx a (mul_pos (ell_pos hr hn) hq)

theorem slice (δ : ℝ) (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hq : 0 < q) (h : ∀ i, a i ≤ q) :
    mean r (fun X => charge (correction n r) (ell n r*q) δ (lin a X)) ≤
      ((n:ℝ)-1)/(n-r) * mean r (fun X => lin a X^2) *
        mean r (fun X => ramp (ell n r*q) (lin a X + δ)) := by
  have p : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have e : (r:ℝ) < n := by exact_mod_cast hn
  have w : mass r a = ((n:ℝ)-1)/(n-r) * variance r a := by
    have := sub_pos.mpr e
    have := sub_pos.mpr p
    unfold mass variance kap
    field_simp
  rw [← variance_eq (by omega) hn ha,← w]
  exact slice_mass δ hr hn ha hq h

#print axioms jump_mean
#print axioms debit_lower
#print axioms slice_mass
#print axioms slice
end Erdos1020.Slice.Clip
