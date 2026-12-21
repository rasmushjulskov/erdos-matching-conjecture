import Erdos1020General.SectionTau

/-! A weighted covariance bound with an exact self-correlation term. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

theorem spectral_cost (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) (hf : ∀ X ∈ layer (r-1) (ground a), 0 ≤ f X ∧ f X ≤ 1) :
    let S := ground a
    let x := 1/(k:ℝ)
    let p := avg (layer (r-1) S) f
    let l := shift f p
    dot (layer r S) (K (r-1) S l) (K (r-1) S l) ≤ tau k r *
      (dropRate n r*x*p*(1-p) + (1-x)*covGap S (r-1) (r-1) f f) := by
  let L := layer (r-1) (ground a)
  let p := avg L f
  let l := shift f p
  have room := (Nat.sub_le r 1).trans (off_room a (off_size hk (by omega) pop).2.2)
  have s := off_spectral a hk hr pop _ (vanishing room f)
  have v : dot L l l ≤ p*(1-p) := by
    have le : (avg L fun X => (f X)^2) ≤ p :=
      avg_mono fun X hx => by rw [sq]; exact mul_le_of_le_one_right (hf X hx).1 (hf X hx).2
    have e : dot L l l = (avg L fun X => (f X)^2)-p^2 := fluctuation room f
    linarith only [e,le]
  have pay : dropRate n r * dot L (op (r-1) (ground a) l) l =
      covGap (ground a) (r-1) (r-1) f f := op_cov a hk hr pop f
  have pos := mul_nonneg (drop_pos hk hr pop).le (by positivity : 0 ≤ 1/(k:ℝ))
  apply s.trans
  rw [sigma_tau a hk hr pop,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (tau_pos hk hr).le
  change dropRate n r * (1/(k:ℝ) * dot L l l +
    (1-1/(k:ℝ)) * dot L (op (r-1) (ground a) l) l) ≤
    dropRate n r * (1/(k:ℝ)) * p * (1-p) + (1-1/(k:ℝ)) * _
  rw [← pay]
  linarith only [mul_le_mul_of_nonneg_left v pos]

theorem test_cost (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f g : Row n → ℝ) (hf : ∀ X ∈ layer (r-1) (ground a), 0 ≤ f X ∧ f X ≤ 1)
    (w V : ℝ) (hv : (avg (layer r (ground a)) fun X => (g X)^2) -
      (avg (layer r (ground a)) g)^2 ≤ V) :
    let S := ground a
    let x := 1/(k:ℝ)
    let p := avg (layer (r-1) S) f
    2*w*covGap S (r-1) r f g ≤ dropRate n r*x*p*(1-p) +
      (1-x)*covGap S (r-1) (r-1) f f + w^2*tau k r*V := by
  have cap := (sizes a hk hr pop).1
  have h := square_gap cap f g (w*tau k r)
  have sp := spectral_cost a hk hr pop f hf
  dsimp only at h sp ⊢
  apply (mul_le_mul_iff_right₀ (tau_pos hk hr)).mp
  linarith only [h,sp,mul_le_mul_of_nonneg_left hv (sq_nonneg (w*tau k r))]

def variance (A d g h p s phi : ℝ) :=
  law A d g h p s phi - (center A d g h p s phi)^2

theorem primed_cost (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (ha : Final a) (p : Pair (k+1) r G H) (s phi w : ℝ) :
    let S := ground a
    let x := 1/(k:ℝ)
    let q := lastMean r a H
    let f := liftPart r a H
    let g := primed k r a G H s phi
    let V := variance (upWeight k r) (rate n r) (mean r (ind G)) (offMean r a H) q s phi
    2*w*covGap S (r-1) r f g ≤ dropRate n r*x*q*(1-q) +
      (1-x)*covGap S (r-1) (r-1) f f + w^2*tau k r*V := by
  have room := (off_size hk (by omega) pop).2.2
  have hf : ∀ X ∈ layer (r-1) (ground a), 0 ≤ liftPart r a H X ∧ liftPart r a H X ≤ 1 := by
    intro X hx
    have h := lifted ha (by omega) p hx
    exact ⟨h.1,h.2.trans (p.range _).2⟩
  have t := test_cost a hk hr pop _ (primed k r a G H s phi) hf w _
    (sub_le_sub (primed_square (by omega) room ha p s phi)
      (le_refl ((avg (layer r (ground a)) (primed k r a G H s phi))^2)))
  dsimp only at t
  rw [mean_lift a room,primed_mean a (by omega) room] at t
  exact t

#print axioms spectral_cost
#print axioms test_cost
#print axioms primed_cost
end Erdos1020.Slice.Ordered.Sections
