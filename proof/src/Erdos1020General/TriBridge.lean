import Erdos1020General.TriLow

/-! From a checked matrix to the sign of the form at real numbers. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri

theorem fill_core (w : Wt ℝ) (c : Sc ℝ) (f : Fre ℝ) (y : Co ℝ) :
    fill w c f ⟨y.g, y.h, y.p, y.q, y.s, y.k, 0, 0, 0, 0⟩ = fill w c f y := rfl

section
variable {C : Type} [Add C] [Mul C] [Neg C] [Zero C] [One C] {F : List (Po C)} {e : Po C → ℝ}
  (h : IsEv e) (p : ∀ f ∈ F, 0 < e f) {z : Po C → Bool} (hz : ∀ q, z q = true → e q = 0) {D : List Nat}
include h p hz
theorem same_spec {f : Fr F} {q : Po C} (s : same z D f q = true) : Fr.ev F e f = (dv e F D)⁻¹ * e q := by
  have a := hz _ s
  rw [h.add, h.neg, h.mul, h.mul] at a
  have ⟨i, j⟩ := join_spec h F f.den D
  have m := (dv_pos F p (join F f.den D).1).ne'
  have q1 := left_ne_zero_of_mul (i ▸ m)
  have q2 := left_ne_zero_of_mul (j ▸ m)
  have n1 := (dv_pos F p f.den).ne'
  have n2 := (dv_pos F p D).ne'
  unfold Fr.ev
  rw [inv_mul_eq_div, div_eq_div_iff n1 n2]
  refine mul_left_cancel₀ q1 (mul_left_cancel₀ q2 ?_)
  linear_combination e (join F f.den D).2.2 * dv e F D * a +
    e q * e (join F f.den D).2.2 * (i - j)
theorem dot_same : ∀ (u : List (Fr F)) v, all2 (same z D) u v = true → ∀ t,
    dot (Fr.ev F e) u t = (dv e F D)⁻¹ * dot e v t
  | [], [], _, t => by simp [dot]
  | [], _ :: _, s, _ => by simp [all2] at s
  | _ :: _, [], s, _ => by simp [all2] at s
  | a :: u, b :: v, _, [] => by simp [dot]
  | a :: u, b :: v, s, t :: ts => by
    simp only [all2, Bool.and_eq_true] at s
    simp only [dot, same_spec h p hz s.1, dot_same u v s.2 ts]; ring
theorem qv_same : ∀ (u : List (List (Fr F))) v, all2 (all2 (same z D)) u v = true → ∀ t,
    qv (Fr.ev F e) u t = (dv e F D)⁻¹ * qv e v t
  | [], [], _, t => by simp [qv]
  | [], _ :: _, s, _ => by simp [all2] at s
  | _ :: _, [], s, _ => by simp [all2] at s
  | a :: u, b :: v, _, [] => by simp [qv]
  | a :: u, b :: v, s, t :: ts => by
    simp only [all2, Bool.and_eq_true] at s
    simp only [qv, dot_same h p hz _ _ s.1, qv_same u v s.2 ts]; ring

omit h p hz in
theorem frame_core {E : Fr F → ℝ} (o : E 1 = 1) (n : E 0 = 0) (v2 v3 v4 v5 v6 : Fr F) (y : Co ℝ) :
    (frame v2 v3 v4 v5 v6).map (fun v => dot E v.l [y.g, y.h - E v2 * y.g, y.p - E v3 * y.g,
      y.q - E v4 * y.g, y.s - E v5 * y.g, y.k - E v6 * y.g]) =
      ⟨y.g, y.h, y.p, y.q, y.s, y.k, 0, 0, 0, 0⟩ := by
  simp only [Co.map, frame, dot, o, n]
  rw [Co.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> ring

/-- A checked matrix that is positive gives a nonnegative form. -/
theorem form_pos {w : Wt (Fr F)} {c : Sc (Fr F)} {f : Fre (Fr F)} {v2 v3 v4 v5 v6 : Fr F}
    {N : List (List (Po C))} (mt : all2 (all2 (same z D)) (mat w c f v2 v3 v4 v5 v6) N = true)
    (ps : ∀ t, 0 ≤ qv e N t) (y : Co ℝ) :
    0 ≤ form rpr (w.map (Fr.ev F e)) (c.map (Fr.ev F e))
      (fill (w.map (Fr.ev F e)) (c.map (Fr.ev F e)) (f.map (Fr.ev F e)) y) := by
  have H := Fr.isEv F h p
  let E := Fr.ev F e
  let t : List ℝ := [y.g, y.h - E v2 * y.g, y.p - E v3 * y.g, y.q - E v4 * y.g, y.s - E v5 * y.g,
    y.k - E v6 * y.g]
  have a := qv_same h p hz _ _ mt t
  have b : 0 ≤ qv E (mat w c f v2 v3 v4 v5 v6) t := by
    rw [a]; exact mul_nonneg (inv_nonneg.mpr (dv_pos F p D).le) (ps t)
  unfold mat at b
  rw [form_eval H, fill_eval H] at b
  rw [frame_core H.one H.zero] at b
  rw [fill_core] at b
  exact b
end
end Erdos1020.Tri
