import EMC.SpectralRatio

/-!
The higher-degree inequalities from the moment system for arbitrary populations.
We use wispiANt's finite filtration, generalizing the critical-size argument
in EMC.SpectralResidual (commit 028de0c3269198abdcb8d6b70db9da5092fbee82).
Here n denotes the number of points *outside* a row.
-/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

def lo (r n : ℕ) : ℝ := ((r-1:ℕ):ℝ) / (n-1:ℕ)
def hi (r n : ℕ) : ℝ := lo r n * (((r-2:ℕ):ℝ) / (n-2:ℕ))
def mult (r n j : ℕ) : ℝ := (-1 / ratio r n 1) * signed r n j

def Band (a b R W Z : ℝ) : Prop :=
  -a * R ≤ W ∧ W ≤ b * R ∧ Z ≤ (b-a)*W + a*b*R

variable {α : Type*} [DecidableEq α] {s : Finset α} {r j n : ℕ} {f : Finset α → ℝ}

def op (r : ℕ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  (-1 / ratio r (s.card-r) 1) * K r s f X

def Higher (s : Finset α) (r : ℕ) : Prop :=
  ∀ f, Van s r 2 f → Band (lo r (s.card-r)) (hi r (s.card-r))
    (dot (layer r s) f f) (dot (layer r s) (op r s f) f)
    (dot (layer r s) (op r s f) (op r s f))

theorem lo_nonneg (r n : ℕ) : 0 ≤ lo r n := by unfold lo; positivity

theorem hi_nonneg (r n : ℕ) : 0 ≤ hi r n :=
  mul_nonneg (lo_nonneg r n) (by positivity)

theorem ratio_pos (hr : 0 < r) (hn : r ≤ n) : 0 < ratio r n 1 := by
  rw [ratio_one]
  exact div_pos (by exact_mod_cast hr) (by exact_mod_cast hr.trans_le hn)

theorem hi_le_lo (hr : 3 ≤ r) (hn : r ≤ n) : hi r n ≤ lo r n := by
  refine mul_le_of_le_one_right (lo_nonneg r n) ?_
  exact (div_le_one (by exact_mod_cast (show 0 < n-2 by omega) :
    (0:ℝ) < (n-2:ℕ))).mpr (by exact_mod_cast Nat.sub_le_sub_right hn 2)

theorem mult_two (hr : 3 ≤ r) (hn : r ≤ n) : mult r n 2 = -lo r n := by
  have hp := ratio_pos (show 0 < r by omega) hn
  rw [mult, signed, ratio_step r n 1, lo]
  field_simp

theorem mult_three (hr : 3 ≤ r) (hn : r ≤ n) : mult r n 3 = hi r n := by
  rw [mult, signed, ratio_step r n 2, hi, ← neg_eq_iff_eq_neg.mpr (mult_two hr hn)]
  unfold mult signed
  ring

theorem mult_band (hr : 3 ≤ r) (hn : r ≤ n) (hj : 2 ≤ j) :
    -lo r n ≤ mult r n j ∧ mult r n j ≤ hi r n := by
  have h := hi_nonneg r n
  have h' := hi_le_lo hr hn
  rcases hj.eq_or_lt with he | he
  · rw [← he, mult_two hr hn]
    exact ⟨le_rfl, by linarith⟩
  have h₃ : |mult r n j| ≤ hi r n := by
    rw [← abs_of_nonneg h, ← mult_three hr hn]
    simp only [mult, abs_mul, abs_signed]
    exact mul_le_mul_of_nonneg_left (ratio_antitone hn he) (abs_nonneg _)
  have he' := abs_le.mp h₃
  exact ⟨(neg_le_neg h').trans he'.1, he'.2⟩

theorem symm_op (s : Finset α) (r : ℕ) (g h : Finset α → ℝ) :
    dot (layer r s) (op r s g) h = dot (layer r s) (op r s h) g := by
  unfold op
  rw [scale, scale, dotK]

theorem van_op (hs : 2*r ≤ s.card) (hf : Van s r j f) : Van s r j (op r s f) := by
  intro B hB hc
  unfold op
  rw [scale, hf.applyK (by omega : r ≤ s.card-r) B hB hc, mul_zero]

theorem op_inc (hs : 2*r ≤ s.card) (hf : Van s r j f)
    {B : Finset α} (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer r s) (op r s f) (inc B) =
      mult r (s.card-r) B.card * dot (layer r s) f (inc B) := by
  unfold op mult
  rw [scale, hf.dotK_inc (by omega) hB hc, mul_assoc]

theorem poly_psd (hs : 2*r ≤ s.card) (hf : Van s r j f) (a b c : ℝ)
    (eig : ∀ i, j ≤ i → i ≤ r →
      0 ≤ a + b * mult r (s.card-r) i + c * mult r (s.card-r) i ^ 2) :
    0 ≤ a * dot (layer r s) f f + b * dot (layer r s) (op r s f) f +
      c * dot (layer r s) (op r s f) (op r s f) := by
  let T := fun (g : Finset α → ℝ) X => a * g X + b * op r s g X + c * op r s (op r s g) X
  have e (g u : Finset α → ℝ) : dot (layer r s) (T g) u =
      a * dot (layer r s) g u + b * dot (layer r s) (op r s g) u +
        c * dot (layer r s) (op r s u) (op r s g) := by
    unfold T
    rw [add, add, scale, scale, scale, symm_op _ _ (op r s g)]
  rw [← e]
  refine psd T ?_ ?_ f hf
  · intro g u
    rw [e, e, comm _ g u, symm_op _ _ g, comm _ (op r s u) (op r s g)]
  intro i hi hir g hg
  refine ⟨_, eig i hi hir,
    hg.lead (fun d => a + b * mult r (s.card-r) d + c * mult r (s.card-r) d ^ 2) ?_⟩
  intro B hB hc
  unfold T
  rw [add, add, scale, scale, scale, op_inc hs (van_op hs hg) hB hc, op_inc hs hg hB hc]
  ring

theorem higher (hr : 3 ≤ r) (hs : 2*r ≤ s.card) : Higher s r := by
  intro g hg
  let a := lo r (s.card-r)
  let b := hi r (s.card-r)
  have h {i : ℕ} (hi : 2 ≤ i) := mult_band hr (show r ≤ s.card-r by omega) hi
  have h₁ := poly_psd hs hg a 1 0 (fun j hj _ => by
    unfold a
    linarith only [(h hj).1])
  have h₂ := poly_psd hs hg b (-1) 0 (fun j hj _ => by
    unfold b
    linarith only [(h hj).2])
  have h₃ := poly_psd hs hg (a*b) (b-a) (-1) (fun j hj _ => by
    obtain ⟨hl,hu⟩ := h hj
    unfold a b
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)])
  dsimp [a,b] at h₁ h₂ h₃
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩

theorem Band.inflate {a b R S W Z : ℝ} (hb : Band a b R W Z) (hl : 0 ≤ a) (hu : 0 ≤ b)
    (hrs : R ≤ S) : Band a b S W Z := by
  exact ⟨(mul_le_mul_of_nonpos_left hrs (neg_nonpos.mpr hl)).trans hb.1,
    hb.2.1.trans (mul_le_mul_of_nonneg_left hrs hu),
    hb.2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hrs (mul_nonneg hl hu)) _)⟩

#print axioms higher
#print axioms Band.inflate
end Erdos1020.Slice
