import Erdos1020General.ClipSample

/-! Apply the one-sided estimate conditionally before averaging over the deleted point. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Clip

variable {ι : Type*} {S : Finset ι} {q h x z v : ℝ} {n r : ℕ} {a : Fin n → ℝ}

def jump (r : ℕ) (a : Fin n → ℝ) (X Y : Row n) :=
  lin a X - lin a Y + lin a Y / B n r

def debit (r : ℕ) (a : Fin n → ℝ) (Q δ : ℝ) (X Y : Row n) :=
  r / ell n r * (jump r a X Y * excess Q (lin a X + δ)) +
    r / (((r-1:ℕ):ℝ)*B n r) * (lin a Y ^ 2 * ramp Q (lin a X + δ))

theorem ell_pos (hr : 2 ≤ r) (hn : r < n) : 0 < ell n r := by
  rw [ell_eq hr hn]
  have := tpos hr
  have := bpos hn
  positivity

theorem inserted (δ : ℝ) (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hq : 0 < q) (h : ∀ i, a i ≤ q) {Y : Row n} (hy : Y ∈ space (r-1) (Fin n)) :
    extend Y (fun X => debit r a (ell n r*q) δ X Y) ≤
      extend Y (fun X => mass r a * ramp (ell n r*q) (lin a X + δ)) := by
  let Q := ell n r*q
  let z := lin a Y - lin a Y / B n r
  let d := shift r a Y
  let p := fun i => ramp Q (z+δ+d i)
  let v := avg Yᶜ (fun i => (d i)^2)
  have he := ell_pos hr hn
  have pos : 0 < Q := mul_pos he hq
  have price := one (space_free hn hy) d pos (fun i _ => shift_le hr hn h hy i)
    (shift_avg hn ha hy) (v := v) rfl (z+δ)
  have np : 0 ≤ avg Yᶜ p := by
    exact div_nonneg (sum_nonneg fun _ _ => ramp_nonneg pos _) (by positivity)
  have w (i : Fin n) (hi : i ∈ Yᶜ) : lin a (insert i Y) = z+d i := by
    have e : lin a (insert i Y) = a i + lin a Y := sum_insert (mem_compl.mp hi)
    rw [e]
    unfold z d shift; ring
  have rj (i : Fin n) (hi : i ∈ Yᶜ) : jump r a (insert i Y) Y = d i := by
    rw [jump,w i hi]
    unfold z; ring
  let t := (r:ℝ) / (((r-1:ℕ):ℝ)*B n r)
  have L : extend Y (fun X => debit r a Q δ X Y) =
      (r:ℝ) / ell n r * avg Yᶜ (fun i => d i * excess Q (z+δ+d i)) +
        t * (lin a Y^2 * avg Yᶜ p) := by
    rw [singleton_mean,← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add]
    refine avg_congr fun i hi => ?_
    dsimp only [debit,p,t]
    rw [w i hi,rj i hi,add_right_comm z]
  have R : extend Y (fun X => mass r a * ramp Q (lin a X + δ)) = mass r a * avg Yᶜ p := by
    rw [singleton_mean,← avg_mul_left]
    exact avg_congr fun i hi => by rw [w i hi,add_right_comm z]
  change extend Y (fun X => debit r a Q δ X Y) ≤ _
  rw [L,R]
  have pay := mul_le_mul_of_nonneg_right (shift_var hr hn ha hy) np
  have lower := mul_le_mul_of_nonneg_left price (show (0:ℝ) ≤ (r:ℝ)/ell n r by positivity)
  change r / ell n r * v * _ ≤ (mass r a - t * lin a Y^2)*_ at pay
  exact le_trans (add_le_add_left lower _) (by linarith only [pay])

theorem debit_upper (δ : ℝ) (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hq : 0 < q) (h : ∀ i, a i ≤ q) :
    JointAvg r (debit r a (ell n r*q) δ) ≤
      mass r a * mean r (fun X => ramp (ell n r*q) (lin a X + δ)) := by
  let f := fun X : Row n => mass r a * ramp (ell n r*q) (lin a X + δ)
  have e : JointAvg r (fun X _ => f X) = mass r a * mean r
      (fun X => ramp (ell n r*q) (lin a X + δ)) := by
    rw [mean,← avg_mul_left]
    refine avg_congr fun X hx => avg_const (powersetCard_nonempty.mpr ?_) _
    rw [(mem_powersetCard.mp hx).2]; omega
  rw [← e,couples (by omega : 1 ≤ r) hn.le,couples (by omega : 1 ≤ r) hn.le]
  exact avg_mono fun _ hy => inserted δ hr hn ha hq h hy

#print axioms inserted
#print axioms debit_upper
end Erdos1020.Slice.Clip
