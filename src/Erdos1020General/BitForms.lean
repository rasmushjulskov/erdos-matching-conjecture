import Erdos1020General.BitLinear

/-! Spectral matrices can use any versions of conditional means
agreeing on the upper layer. This removes all off-layer conventions. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {ι : Type*} [Fintype ι]
variable {M T : Row n} {G : Family n} {H f g f' g' : Row n → ℝ}

def Same (r : ℕ) (f g : Row n → ℝ) := ∀ X ∈ space r (Fin n), f X = g X

theorem Same.mean (a : Same r f f') : Slice.mean r f = Slice.mean r f' := avg_congr a

theorem Same.ip (a : Same r f f') (b : Same r g g') :
    Slice.ip r f g = Slice.ip r f' g' :=
  avg_congr fun X hx => congrArg₂ (· * ·) (a X hx) (b X hx)

theorem Same.coeff (a : Same r f f') : EMC.coeff r f = EMC.coeff r f' := by
  ext i
  have t := a.ip (g := atLabel i) (g' := atLabel i) (fun _ _ => rfl)
  have w := a.mean
  unfold Slice.ip dot space at t
  unfold Slice.mean space at w
  unfold EMC.coeff
  unfold atLabel at t
  rw [t,w]

theorem Same.gram (a : Same r f f') (b : Same r g g') :
    linearGram r f g = linearGram r f' g' := by
  unfold linearGram linPart
  rw [a.coeff,b.coeff]

theorem Same.disjoint (a : Same r f f') : D r f = D r f' := by
  ext X
  rw [D,D,a.mean]
  have e : K r univ f X = K r univ f' X :=
    avg_congr fun Y hy => a Y (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩)
  rw [e]

def jointResidual (r : ℕ) (H : Row n → ℝ) (F : ι → Feature n)
    (q : ι → Row n → ℝ) (i j : ι) :=
  productMean r H (F i) (F j) - mean r (q i) * mean r (q j) - linearGram r (q i) (q j)

theorem Frame.feature_band (p : Frame m r M T) (o : Pair (m+1) r G H)
    (F : ι → Feature n) (q : ι → Row n → ℝ)
    (e : ∀ i, Same r (project r H (F i)) (q i)) :
    MatrixBand (lo r (n-r)) (hi r (n-r)) (jointResidual r H F q) (W r q) (Z r q) := by
  let f := fun i => project r H (F i)
  have a : jointResidual r H F f = jointResidual r H F q := by
    ext i j
    rw [jointResidual,jointResidual,(e i).mean,(e j).mean,(e i).gram (e j)]
  have b : W r f = W r q := by
    ext i j
    rw [W,W,(e i).disjoint,(e i).gram (e j)]
    exact congrArg (· - linearGram r (q i) (q j)) (Same.ip (fun _ _ => rfl) (e j))
  have c : Z r f = Z r q := by
    ext i j
    rw [Z,Z,(e i).disjoint,(e j).disjoint,(e i).gram (e j)]
  rw [← a,← b,← c]
  exact p.flag_band o F

theorem project_plain (r : ℕ) (H f : Row n → ℝ) : Same r (project r H (plain f)) f :=
  fun _ hx => plain_proj H f hx

theorem project_test (m r : ℕ) (G : Family n) (H f : Row n → ℝ) :
    Same r (project r H (tested m r G f)) (fun X => upperTest m r G H X * f X) :=
  fun _ hx => test_proj m G H f hx

theorem project_test_one (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    Same r (project r H (tested m r G (fun _ => 1))) (upperTest m r G H) := by
  intro X hx
  rw [test_proj _ _ _ _ hx,mul_one]

theorem project_hit_one (r : ℕ) (H : Row n → ℝ) :
    project r H (hit (fun _ => 1)) = nested (r-1) H := by simp [hit_proj]

#print axioms Same.disjoint
#print axioms Same.gram
#print axioms Frame.feature_band
#print axioms project_test_one
end Erdos1020.Slice.Traces
