import Erdos1020General.SectionQuad

/-! A positive-part version of the opposite-order bound on two disjoint
samples. The scale of the centred absolute moment is determined by the
degree-one multiplier, with no separate loss at small ranks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
variable {S : Row n} {t : ℕ} {f g : Row n → ℝ} {w : ℝ}

theorem opposite_part (ht : 1 ≤ t) (room : r+t ≤ S.card)
    (hf : Left S f) (hg : Decreasing g) (c : ℝ) :
    dot (layer r S) f (fun X => max 0 (K t S g X-c)) ≤
      avg (layer r S) f * avg (layer r S) (fun X => max 0 (K t S g X-c)) := by
  let k := fun X => max 0 (K t S g X-c)
  have he : Left S (fun X => -k X) := by
    intro i hi j hj hij Z hz ui uj
    have d := left_compl S (hg.average ht) i hi j hj hij Z hz ui uj
    dsimp only [k]
    apply neg_le_neg
    apply max_le_max le_rfl
    exact sub_le_sub ((sub_le_sub_iff_left 1).mp d) le_rfl
  have p := Ordered.positive S r (by omega) _ _ hf he
  simp only [avg,mul_neg,sum_neg_distrib,neg_div,neg_le_neg_iff] at p
  exact p

theorem cen_cross (room : t+r ≤ S.card) (g : Row n → ℝ) :
    let c := avg (layer t S) g
    (avg (layer r S) fun X => (K t S g X-c)^2) ≤
      Slice.factor S.card t r 1 * (avg (layer t S) fun Y => (g Y-c)^2) := by
  intro c
  have v := cross_bound room 1 _ (vanishing (by omega : t ≤ S.card) g)
  simp only [dot,← sq] at v
  apply le_trans _ v
  refine avg_mono fun X hx => ?_
  have h := mem_powersetCard.mp hx
  have he : (layer t (S \ X)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_sdiff_of_subset h.1,h.2]; omega)
  unfold K shift
  rw [avg_sub,avg_const he]

theorem half_moment (hr : r ≤ S.card) (g : Row n → ℝ)
    (hz : avg (layer r S) g = 0) :
    4*(avg (layer r S) fun X => max 0 (g X))^2 ≤
      avg (layer r S) (fun X => g X ^ 2) := by
  let t := fun X => |g X|
  have e : 2*(avg (layer r S) fun X => max 0 (g X)) = avg (layer r S) t := by
    conv_rhs => rw [← add_zero (avg _ t),← hz,← avg_add]
    rw [← avg_mul_left]
    exact avg_congr fun X _ => by
      dsimp only [t]
      rcases le_total 0 (g X) with h|h
      · rw [max_eq_right h,abs_of_nonneg h]; ring
      rw [max_eq_left h,abs_of_nonpos h]; ring
  have p := fluctuation hr t
  dsimp only at p
  have q : 0 ≤ dot (layer r S) (shift t (avg (layer r S) t)) (shift t (avg (layer r S) t)) :=
    div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  rw [p,← e] at q
  simp only [t,sq_abs] at q
  linarith only [q]

theorem bounded_part (ht : 1 ≤ t) (room : r+t ≤ S.card) (hg : Decreasing g)
    (hf : Left S f)
    (cap : ∀ X ∈ layer t S, 0 ≤ g X ∧ g X ≤ 1) :
    let c := avg (layer t S) g
    let u := avg (layer r S) (fun X => max 0 (K t S g X-c))
    dot (layer r S) f (fun X => max 0 (K t S g X-c)) ≤ avg (layer r S) f * u ∧
    16*u^2 ≤ Slice.factor S.card t r 1 := by
  intro c u
  refine ⟨opposite_part ht room hf hg c,?_⟩
  have hz : avg (layer r S) (fun X => K t S g X-c) = 0 := by
    unfold K
    rw [avg_sub,avg_const (powersetCard_nonempty.mpr (by omega : r ≤ S.card)),
      avg_disj_marginal _ _ _ room]
    exact sub_self _
  have f₁ : 0 ≤ Slice.factor S.card t r 1 :=
    mul_nonneg (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)
  have hh := half_moment (by omega : r ≤ S.card) _ hz
  have hb : (avg (layer t S) fun Y => (g Y-c)^2) ≤ 1/4 := by
    have e : (avg (layer t S) fun Y => (g Y-c)^2) =
        (avg (layer t S) fun Y => (g Y)^2)-c^2 := by
      simpa only [dot,shift,← sq] using fluctuation (by omega : t ≤ S.card) g
    rw [e]
    have b : (avg (layer t S) fun Y => g Y ^ 2) ≤ c :=
      avg_mono fun Y hy => sq_le (cap Y hy).1 (cap Y hy).2
    linarith only [b,sq_nonneg (c-1/2)]
  have l := (hh.trans (cen_cross (by omega : t+r ≤ S.card) g)).trans
    (mul_le_mul_of_nonneg_left hb f₁)
  unfold u
  linarith only [l]

#print axioms opposite_part
#print axioms cen_cross
#print axioms bounded_part
end Erdos1020.Slice.LinkPrice
