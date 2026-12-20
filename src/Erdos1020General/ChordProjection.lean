import Erdos1020General.ChordBand
import EMC.SpectralProj

/-! Remove the constant and linear projections from the centred disjoint
average. We use the counting and projection lemmas of EMC.MomentsProj and
EMC.SpectralProj, without a restriction to a critical population. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ}

abbrev space (r : ℕ) (α : Type*) [Fintype α] := layer r (univ : Finset α)

def mean (r : ℕ) (f : Finset α → ℝ) : ℝ := avg (space r α) f
def linPart (r : ℕ) (f : Finset α → ℝ) := lin (coeff r f)
def rest (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  f X - mean r f - linPart r f X

def D (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  (mean r f - K r univ f X) / ratio r (Fintype.card α-r) 1

def ip (r : ℕ) (f g : Finset α → ℝ) : ℝ := dot (space r α) f g
def cov (r : ℕ) (f g : Finset α → ℝ) := ip r f g - mean r f * mean r g
def linearGram (r : ℕ) (f g : Finset α → ℝ) := ip r (linPart r f) (linPart r g)

def Projected (r : ℕ) (f : Finset α → ℝ) : Prop :=
  let n := Fintype.card α-r
  let l := linearGram r f f
  Band (lo r n) (hi r n) (cov r f f - l) (ip r (D r f) f - l) (ip r (D r f) (D r f) - l)

theorem van_rest (hr : 0 < r) (hn : r < Fintype.card α) (f : Finset α → ℝ) :
    Van univ r 2 (rest r f) := by
  have he : (space r α).Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  intro B _ hc
  by_cases h : B.card = 0
  · rw [card_eq_zero.mp h]
    simp only [dot, inc, empty_subset, ↓reduceIte, mul_one, rest, linPart, avg_sub, avg_const he,
      avg_lin hn.le (sum_coeff r f), mean, space, sub_self]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
  simpa only [dot, inc, rest, mean, linPart, space, singleton_subset_iff] using
    avg_residual_coord hr hn f i

def Drest (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  D r f X - 0 - linPart r f X

theorem op_rest (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f : Finset α → ℝ)
    {X : Finset α} (hX : X ∈ space r α) :
    op r univ (rest r f) X = Drest r f X := by
  have hc : (univ \ X).card = Fintype.card α-r := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, (mem_powersetCard.mp hX).2]
  have hl : lin (coeff r f) (univ \ X) = -lin (coeff r f) X := by
    rw [lin, sum_outside, sum_coeff, zero_sub]; rfl
  have h : r ≤ (univ \ X).card := hc.symm ▸ (show r ≤ Fintype.card α-r by omega)
  have hp := ratio_pos hr (show r ≤ Fintype.card α-r by omega)
  unfold op rest Drest linPart D K
  rw [avg_sub, avg_sub, avg_const (powersetCard_nonempty.mpr h), restricted_lin _ h, hc, hl,
    card_univ, ← ratio_one]
  field_simp
  ring

theorem van_Drest (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f : Finset α → ℝ) :
    Van univ r 2 (Drest r f) := by
  have hs : 2*r ≤ (univ : Finset α).card := by rwa [card_univ]
  exact (van_op hs (van_rest hr (by omega) f)).congr (fun _ hX => op_rest hr hn f hX)

theorem dot_affine {f g : Finset α → ℝ} {a b : α → ℝ} {m n : ℝ} (hn : r ≤ Fintype.card α)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hf : Van univ r 2 (fun X => f X - m - lin a X))
    (hg : Van univ r 2 (fun X => g X - n - lin b X)) :
    ip r (fun X => f X - m - lin a X) (fun X => g X - n - lin b X) =
      ip r f g - m * n - ip r (lin a) (lin b) := by
  have he : (space r α).Nonempty := powersetCard_nonempty.mpr (by rwa [card_univ])
  have x := hf.mean (by decide)
  have y := hg.mean (by decide)
  have u := (hf.lin_mul b).mean (by decide)
  have v := (hg.lin_mul a).mean (by decide)
  have z : dot (space r α) (lin b) (lin a) = dot (space r α) (lin a) (lin b) := comm _ _ _
  have w : dot (space r α) g (lin a) = dot (space r α) (lin a) g := comm _ _ _
  unfold ip
  unfold dot at z w ⊢
  simp only [sub_mul, mul_sub, avg_sub, avg_mul_right, avg_mul_left, avg_const he,
    avg_lin hn ha, avg_lin hn hb, space, mul_zero, zero_mul] at x y u v z w ⊢
  linear_combination -u - v - m * y - n * x - z + w

theorem rest_pair (hr : 0 < r) (hn : r < Fintype.card α) (f g : Finset α → ℝ) :
    ip r (rest r f) (rest r g) = cov r f g - linearGram r f g :=
  dot_affine hn.le (sum_coeff r f) (sum_coeff r g) (van_rest hr hn f) (van_rest hr hn g)

theorem first_pair (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f g : Finset α → ℝ) :
    ip r (Drest r f) (rest r g) = ip r (D r f) g - linearGram r f g := by
  have h := dot_affine (r := r) (α := α) (by omega) (sum_coeff r f) (sum_coeff r g)
    (van_Drest hr hn f) (van_rest hr (by omega) g)
  rw [zero_mul, sub_zero] at h
  exact h

theorem second_pair (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f g : Finset α → ℝ) :
    ip r (Drest r f) (Drest r g) = ip r (D r f) (D r g) - linearGram r f g := by
  have h := dot_affine (r := r) (α := α) (by omega) (sum_coeff r f) (sum_coeff r g)
    (van_Drest hr hn f) (van_Drest hr hn g)
  rw [zero_mul, sub_zero] at h
  exact h

theorem projected (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α) (f : Finset α → ℝ) :
    Projected r f := by
  have hr' : 0 < r := by omega
  have hs : 2*r ≤ (univ : Finset α).card := by rwa [card_univ]
  have h := higher hr hs _ (van_rest hr' (by omega) f)
  have e : ∀ X ∈ layer r univ, op r univ (rest r f) X = Drest r f X :=
    fun _ hX => op_rest hr' hn f hX
  rw [card_univ, dot_congr e (rest r f),
    dot_congr e (op r univ (rest r f)),
    comm _ (Drest r f) (op r univ (rest r f)), dot_congr e (Drest r f)] at h
  unfold Projected
  dsimp only
  rw [← rest_pair hr' (by omega) f f, ← first_pair hr' hn f f, ← second_pair hr' hn f f]
  exact h

#print axioms rest_pair
#print axioms first_pair
#print axioms second_pair
#print axioms projected
end Erdos1020.Slice
