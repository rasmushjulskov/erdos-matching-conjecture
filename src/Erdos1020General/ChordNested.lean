import Erdos1020General.ChordBand
import EMC.SpectralMixed

/-! Squared norms of disjoint and nested averages between arbitrary layers.
Complementation is used to turn inclusion into disjointness. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {α : Type*} [DecidableEq α] {s : Finset α} {r t d : ℕ} {f : Finset α → ℝ}

def factor (n r t d : ℕ) := ratio r (n-t) d * ratio t (n-r) d

def CrossBound (s : Finset α) (r t d : ℕ) : Prop :=
  ∀ f, Van s r d f → dot (layer t s) (K r s f) (K r s f) ≤
    factor s.card r t d * dot (layer r s) f f

def nested (t : ℕ) (f : Finset α → ℝ) (X : Finset α) := avg (layer t X) f

def NestedBound (s : Finset α) (r t d : ℕ) : Prop :=
  ∀ f, Van s t d f → dot (layer r s) (nested t f) (nested t f) ≤
    (ratio t r d * ratio (s.card-r) (s.card-t) d) * dot (layer t s) f f

theorem factor_anti {n : ℕ} (h : r+t ≤ n) : Antitone (factor n r t) := by
  intro i j hij
  exact mul_le_mul (ratio_antitone (show r ≤ n-t by omega) hij)
    (ratio_antitone (show t ≤ n-r by omega) hij) (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)

theorem cross_bound (h : r+t ≤ s.card) (d : ℕ) : CrossBound s r t d := by
  let c := factor s.card r t d
  let T := fun (g : Finset α → ℝ) X => c * g X - K t s (K r s g) X
  have E (g u : Finset α → ℝ) : dot (layer r s) (T g) u =
      c * dot (layer r s) g u - dot (layer t s) (K r s u) (K r s g) := by
    unfold T
    rw [sub, scale, dotK]
  intro f hf
  rw [← sub_nonneg]
  change 0 ≤ c * _ - _
  rw [← E]
  refine psd T ?_ ?_ f hf
  · intro g u
    rw [E, E, comm _ g u, comm (layer t s)]
  intro j hj _ g hg
  refine ⟨_, sub_nonneg.mpr (factor_anti h hj),
    hg.lead (fun i => c - factor s.card r t i) ?_⟩
  intro B hB hc
  unfold T factor
  rw [sub, scale, (hg.applyK (l := t) (by omega)).dotK_inc (by omega) hB hc,
    hg.dotK_inc (by omega) hB hc, ← mul_assoc (signed _ _ _), signed, signed,
    mul_mul_mul_comm ((-1:ℝ)^B.card) (ratio _ _ _), ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul, sub_mul]

theorem cross_contract (h : r+t ≤ s.card) (f : Finset α → ℝ) :
    dot (layer t s) (K r s f) (K r s f) ≤ dot (layer r s) f f := by
  have hf : Van s r 0 f := fun _ _ e => False.elim (Nat.not_lt_zero _ e)
  simpa [factor, ratio] using cross_bound h 0 f hf

theorem nested_bound (ht : t ≤ r) (hr : r ≤ s.card) (d : ℕ) : NestedBound s r t d := by
  intro f hf
  have e : dot (layer r s) (nested t f) (nested t f) =
      dot (layer r s) (K (s.card-r) s (K t s f)) (K (s.card-r) s (K t s f)) := by
    exact avg_congr fun X hX => by rw [K_compl hr t f hX]; rfl
  rw [e]
  apply le_trans (cross_contract (show (s.card-r)+r ≤ s.card by omega) _)
  have he := cross_bound (show t+(s.card-r) ≤ s.card by omega) d f hf
  rw [factor, Nat.sub_sub_self hr] at he
  exact he

theorem nested_variance (ht : t ≤ r) (hr : r ≤ s.card) (f : Finset α → ℝ) :
    let a := avg (layer t s) f
    avg (layer r s) (fun X => (nested t f X - a)^2) ≤
      ((t:ℝ)/r * (((s.card-r:ℕ):ℝ)/(s.card-t:ℕ))) *
      avg (layer t s) (fun X => (f X - a)^2) := by
  intro a
  let g X := f X - a
  have hg : Van s t 1 g := Van.centered (by
    rw [show g = _ from rfl, avg_sub, avg_const (powersetCard_nonempty.mpr (ht.trans hr))]
    exact sub_self _)
  have he := nested_bound ht hr 1 g hg
  rw [ratio_one, ratio_one] at he
  simp only [sq]
  apply le_trans (le_of_eq ?_) he
  apply avg_congr
  intro X hX
  have hc : t ≤ X.card := (mem_powersetCard.mp hX).2.symm ▸ ht
  unfold nested g
  rw [avg_sub, avg_const (powersetCard_nonempty.mpr hc)]

#print axioms cross_bound
#print axioms nested_bound
#print axioms nested_variance

end Erdos1020.Slice
