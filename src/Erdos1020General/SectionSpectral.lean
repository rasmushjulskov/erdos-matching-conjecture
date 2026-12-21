import Erdos1020General.SectionCross

/-! A mixed disjointness bound. Keep degree one exactly and use the
same dimensionless cap on the two higher multipliers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n r t j : ℕ} {S : Row n} {x : ℝ}

theorem signed_floor (ht : 1 ≤ t) (hn : t ≤ n) (hj : 2 ≤ j) :
    -lo t n ≤ mult t n j := by
  have e : mult t n 2 = -lo t n := by
    have hp := ratio_pos ht hn
    rw [mult, signed, ratio_step t n 1,lo]
    field_simp
  have h : |mult t n j| ≤ |mult t n 2| := by
    simp only [mult,abs_mul,abs_signed]
    exact mul_le_mul_of_nonneg_left (ratio_antitone hn hj) (abs_nonneg _)
  rw [e,abs_neg,abs_of_nonneg (lo_nonneg _ _)] at h
  exact (abs_le.mp h).1

theorem two_factor (r t n : ℕ) :
    Slice.factor n t r 2 = lo t (n-r) * lo r (n-t) * Slice.factor n t r 1 := by
  rw [Slice.factor,ratio_step _ _ 1,ratio_step r _ 1]
  unfold lo Slice.factor
  ring

theorem comparison_mult (ht : 1 ≤ t) (ht' : t ≤ r) (room : t+r ≤ n)
    (hx : x ≤ 1) (h1 : lo t (n-t) ≤ x)
    (h2 : lo t (n-r) ≤ x) (h3 : lo r (n-t) ≤ x) (hj : 1 ≤ j) :
    Slice.factor n t r j ≤ Slice.factor n t r 1 *
      (x + (1-x)*mult t (n-t) j) := by
  have tn : t ≤ n-t := by omega
  rcases hj.eq_or_lt with rfl|jh
  · have e : mult t (n-t) 1 = 1 := by
      have hp := ratio_pos ht tn
      rw [mult,signed,pow_one]
      field_simp
    rw [e,mul_one,add_sub_cancel,mul_one]
  have hu : -x ≤ mult t (n-t) j := (neg_le_neg h1).trans (signed_floor ht tn jh)
  apply (factor_anti room (show 2 ≤ j from jh)).trans
  rw [two_factor,mul_comm _ (Slice.factor n t r 1)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ratio_nonneg _ _ _) (ratio_nonneg _ _ _))
  have p := mul_le_mul h2 h3 (lo_nonneg _ _) ((lo_nonneg _ _).trans h2)
  linarith only [p,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx)]

theorem two_sizes (ht : 1 ≤ t) (ht' : t ≤ r) (room : t+r ≤ S.card)
    (hx : x ≤ 1) (h1 : lo t (S.card-t) ≤ x)
    (h2 : lo t (S.card-r) ≤ x) (h3 : lo r (S.card-t) ≤ x)
    (f : Row n → ℝ) (hf : Van S t 1 f) :
    dot (layer r S) (K t S f) (K t S f) ≤ Slice.factor S.card t r 1 *
      (x * dot (layer t S) f f + (1-x) * dot (layer t S) (op t S f) f) := by
  let c := Slice.factor S.card t r 1
  let T := fun (g : Row n → ℝ) X =>
    c * (x * g X + (1-x) * op t S g X) - K r S (K t S g) X
  have E (g u : Row n → ℝ) : dot (layer t S) (T g) u =
      c * (x * dot (layer t S) g u + (1-x) * dot (layer t S) (op t S g) u)
        - dot (layer r S) (K t S u) (K t S g) := by
    unfold T
    rw [sub,scale,add,scale,scale,dotK]
  rw [← sub_nonneg]
  change 0 ≤ c * _ - _
  rw [← E]
  refine psd T ?_ ?_ f hf
  · intro g u
    rw [E,E,comm _ g u,symm_op _ _ g,comm (layer r S)]
  intro j hj _ g hg
  refine ⟨_, sub_nonneg.mpr (comparison_mult ht ht' room hx h1 h2 h3 hj),
    hg.lead (fun i => c * (x+(1-x)*mult t (S.card-t) i) - Slice.factor S.card t r i) ?_⟩
  intro B hB hc
  unfold T
  rw [sub,scale,add,scale,scale,op_inc (by omega) hg hB hc,
    (hg.applyK (l := r) (by omega)).dotK_inc (by omega) hB hc, hg.dotK_inc (by omega) hB hc,
    ← mul_assoc (signed _ _ _),signed,signed,mul_mul_mul_comm ((-1:ℝ)^B.card) (ratio _ _ _),
    ← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  unfold Slice.factor
  ring

#print axioms signed_floor
#print axioms comparison_mult
#print axioms two_sizes
end Erdos1020.Slice.Ordered.Sections
