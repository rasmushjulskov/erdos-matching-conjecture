import Erdos1020General.TriBridge
import Erdos1020General.TriLowData
import Erdos1020General.TriScal

/-! The form is nonnegative in degrees one to four. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {r d : ℕ}

abbrev vz (x : ℝ) : Pz → ℝ := Po.ev zr x
/-- The real weights at `x`. -/
def wX (x : ℝ) : Wt ℝ := wts.map (vz x)

theorem ev_z (x : ℝ) : IsEv (vz x) := Po.isEv isEv_int x
theorem zi_spec {x : ℝ} (q : Pz) (h : zi q = true) : vz x q = 0 := by
  change List ℤ at q
  induction q with
  | nil => rfl
  | cons a p i =>
    simp only [zi, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    show (a:ℝ) + x * Po.ev zr x p = 0
    rw [h.1, show Po.ev zr x p = 0 from i h.2]; simp
theorem ps_spec {n : ℕ} {a b m : ℤ} {N} (s : seg (psd 6) n a b m N = true) (hm : 0 < m) (ab : a < b)
    {x : ℝ} (lo : a ≤ m * x) (hi : m * x ≤ b) (t) : 0 ≤ qv (vz x) N t :=
  seg_spec isEv_int (fun a c => by simp [Zs.sm]) (fun M => psd_spec 6 M) s hm ab lo hi t
theorem up_x {F : List Pz} (x : ℝ) : (emb wts : Wt (Fr F)).map (Fr.ev F (vz x)) = wX x := by
  have one (p : Pz) : Fr.ev F (vz x) ⟨p, []⟩ = vz x p := by
    unfold Fr.ev; rw [Fr.dv_nil, div_one]
  simp only [emb, wX, Wt.map, one]

/-- All factors are positive. -/
def Al (x : ℝ) : List Pz → Prop
  | [] => True
  | f :: F => 0 < vz x f ∧ Al x F
theorem Al.all {x : ℝ} : ∀ {F : List Pz}, Al x F → ∀ f ∈ F, 0 < vz x f
  | f :: _, h, g, hg => by
    rcases List.mem_cons.mp hg with e | e
    · rw [e]; exact h.1
    · exact h.2.all g e

/-- What the certificate needs from one degree. -/
def Pos (r d : ℕ) : Prop := ∃ f : Fre ℝ, ∀ y : Co ℝ,
  0 ≤ form rpr (wX (1/r)) (scR (wX (1/r)) r d) (fill (wX (1/r)) (scR (wX (1/r)) r d) f y)

theorem pos_of {F : List Pz} {c : Sc (Fr F)} {f : Fre (Fr F)} {v2 v3 v4 v5 v6 : Fr F} {D : List ℕ}
    {N : List (List Pz)} (mt : all2 (all2 (same zi D)) (mat (emb wts) c f v2 v3 v4 v5 v6) N = true)
    (p : Al (1/r) F) (ps : ∀ t, 0 ≤ qv (vz (1/r)) N t)
    (e : scR (wX (1/r)) r d = c.map (Fr.ev F (vz (1/r)))) : Pos r d := by
  refine ⟨f.map (Fr.ev F (vz (1/r))), fun y => ?_⟩
  have := form_pos (ev_z _) p.all zi_spec mt ps y
  rwa [up_x, ← e] at this

/-- Closes the comparison of one scalar. -/
macro "scal" : tactic => `(tactic| (
  push_cast
  norm_num
  try simp only [← sub_eq_add_neg]
  try first | done | exact Or.inl trivial | (left; ring1) | ring1 | (field_simp; done) | (field_simp; ring1)))

section
variable (hr : 3 ≤ r)
include hr
theorem x_le : (0:ℝ) < 1/r ∧ (1:ℝ)/r ≤ 1/3 := by
  have p : (3:ℝ) ≤ r := by exact_mod_cast hr
  exact ⟨by positivity, by gcongr⟩

set_option maxHeartbeats 1000000 in
theorem pos_one : Pos r 1 := by
  obtain ⟨x0, x1⟩ := x_le hr
  have r0 := rho_x (r := r) (d := 0) (by omega) rfl (by omega)
  rw [rho_zero] at r0
  norm_num only at r0
  have hD := del_x (r := r) (d := 1) (by omega) rfl
  have hs := sig_x (r := r) (d := 1) (by omega) rfl
  have hb : bet r 1 = 1/r * (3 - 1/r) / 2 := by unfold bet; rw [hD]; push_cast; ring
  have bn : bet r 1 ≠ 0 := by rw [hb]; have : (0:ℝ) < 3 - 1/r := by linarith
                              positivity
  have h1 := bq_x (by omega) rfl bn
  have h2 := bs_x (by omega) rfl bn
  have h3 := mm_x (by omega) rfl bn
  have h4 := mu_x (r := r) (by omega) rfl
  have h5 := xi_x (r := r) (d := 1) (by omega) rfl
  have h6 := kap_x (r := r) (d := 1) (by omega) rfl
  refine pos_of (c := c1) mat1 ?_ (fun t => ?_) ?_
  · generalize (1:ℝ)/r = x at x0 x1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> simp only [Po.ev] <;> push_cast <;> first | linarith | nlinarith
  · rcases le_total ((1:ℝ)/r) (1/6) with a | a
    · exact ps_spec pos1a (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) t
    · exact ps_spec pos1b (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) t
  · unfold scR
    rw [ite_eq_left rfl, ite_eq_left rfl, h6, h1, h2, h3, h4, h5, hs, hb, hD, r0]
    generalize (1:ℝ)/r = x at x0 x1
    have n0 : 2 - x ≠ 0 := by linarith
    have n1 : 3 - x ≠ 0 := by linarith
    have m0 : 1 + x ≠ 0 := by linarith
    simp only [c1, Sc.map, Fr.ev, F1, dv, Po.ev, show (1 : Fr F1) = ⟨([1] : List ℤ), []⟩ from rfl,
      show (0 : Fr F1) = ⟨([] : List ℤ), []⟩ from rfl, wX, wts, Wt.map]
    rw [Sc.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals scal

set_option maxHeartbeats 1000000 in
theorem pos_two : Pos r 2 := by
  obtain ⟨x0, x1⟩ := x_le hr
  have r0 := rho_x (r := r) (d := 0) (by omega) rfl (by omega)
  have r1 := rho_x (r := r) (d := 1) (by omega) rfl (by omega)
  rw [rho_zero] at r0
  rw [r0] at r1
  norm_num only at r1
  have hD := del_x (r := r) (d := 2) (by omega) rfl
  have hs := sig_x (r := r) (d := 2) (by omega) rfl
  have hb : bet r 2 = 1/r * (3 - 2 * (1/r)) := by unfold bet; rw [hD]; push_cast; ring
  have bn : bet r 2 ≠ 0 := by rw [hb]; have : (0:ℝ) < 3 - 2 * (1/r) := by linarith
                              positivity
  have h1 := bq_x (by omega) rfl bn
  have h2 := bs_x (by omega) rfl bn
  have h3 := mm_x (by omega) rfl bn
  have h4 := mu_x (r := r) (by omega) rfl
  have h5 := xi_x (r := r) (d := 2) (by omega) rfl
  have h6 := kap_x (r := r) (d := 2) (by omega) rfl
  refine pos_of (c := c2) mat2 ?_ (fun t => ?_) ?_
  · generalize (1:ℝ)/r = x at x0 x1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> simp only [Po.ev] <;> push_cast <;> first | linarith | nlinarith
  · rcases le_total ((1:ℝ)/r) (1/6) with a | a
    · exact ps_spec pos2a (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) t
    · exact ps_spec pos2b (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) t
  · unfold scR
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), h1, h2, h3, h4, h5, hs, hb, hD, r1]
    generalize (1:ℝ)/r = x at x0 x1
    have n0 : 2 - x ≠ 0 := by linarith
    have n1 : 3 - x * 2 ≠ 0 := by linarith
    have n2 : 3 - 2 * x ≠ 0 := by linarith
    have n3 : 1 - x ≠ 0 := by linarith
    have n4 : 5 - x * 2 ≠ 0 := by linarith
    have n5 : 5 - x ≠ 0 := by linarith
    have m0 : 1 + x ≠ 0 := by linarith
    simp only [c2, Sc.map, Fr.ev, F2, dv, Po.ev, show (1 : Fr F2) = ⟨([1] : List ℤ), []⟩ from rfl,
      show (0 : Fr F2) = ⟨([] : List ℤ), []⟩ from rfl, wX, wts, Wt.map]
    rw [Sc.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals scal

set_option maxHeartbeats 1000000 in
theorem pos_three : Pos r 3 := by
  obtain ⟨x0, x1⟩ := x_le hr
  have r0 := rho_x (r := r) (d := 0) (by omega) rfl (by omega)
  have r1 := rho_x (r := r) (d := 1) (by omega) rfl (by omega)
  have r2 := rho_x (r := r) (d := 2) (by omega) rfl (by omega)
  rw [rho_zero] at r0
  rw [r0] at r1
  rw [r1] at r2
  norm_num only at r2
  have hD := del_x (r := r) (d := 3) (by omega) rfl
  have hs := sig_x (r := r) (d := 3) (by omega) rfl
  have hb : bet r 3 = 9 * (1/r) * (1 - 1/r) / 2 := by unfold bet; rw [hD]; push_cast; ring
  have bn : bet r 3 ≠ 0 := by rw [hb]; have : (0:ℝ) < 1 - (1:ℝ)/r := by linarith
                              positivity
  have h1 := bq_x (by omega) rfl bn
  have h2 := bs_x (by omega) rfl bn
  have h3 := mm_x (by omega) rfl bn
  have h4 := mu_x (r := r) (by omega) rfl
  have h5 := xi_x (r := r) (d := 3) (by omega) rfl
  have h6 := kap_x (r := r) (d := 3) (by omega) rfl
  refine pos_of (c := c3) mat3 ?_ (fun t => ?_) ?_
  · generalize (1:ℝ)/r = x at x0 x1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> simp only [Po.ev] <;> push_cast <;> first | linarith | nlinarith
  · exact ps_spec pos3 (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) t
  · unfold scR
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), h1, h2, h3, h4, h5, hs, hb, hD, r2]
    generalize (1:ℝ)/r = x at x0 x1
    have n0 : 2 - x ≠ 0 := by linarith
    have n1 : 2 - x * 3 ≠ 0 := by linarith
    have n2 : 1 - x ≠ 0 := by linarith
    have m0 : 1 + x ≠ 0 := by linarith
    simp only [c3, Sc.map, Fr.ev, F3, dv, Po.ev, show (1 : Fr F3) = ⟨([1] : List ℤ), []⟩ from rfl,
      show (0 : Fr F3) = ⟨([] : List ℤ), []⟩ from rfl, wX, wts, Wt.map]
    rw [Sc.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals scal

set_option maxHeartbeats 1000000 in
theorem pos_four (h4 : 4 ≤ r) : Pos r 4 := by
  obtain ⟨x0, x1⟩ := x_le hr
  have x2 : (1:ℝ)/r ≤ 1/4 := by have : (4:ℝ) ≤ r := by exact_mod_cast h4
                                gcongr
  have r0 := rho_x (r := r) (d := 0) (by omega) rfl (by omega)
  have r1 := rho_x (r := r) (d := 1) (by omega) rfl (by omega)
  have r2 := rho_x (r := r) (d := 2) (by omega) rfl (by omega)
  have r3 := rho_x (r := r) (d := 3) (by omega) rfl (by omega)
  rw [rho_zero] at r0
  rw [r0] at r1
  rw [r1] at r2
  rw [r2] at r3
  norm_num only at r3
  have hD := del_x (r := r) (d := 4) (by omega) rfl
  have hs := sig_x (r := r) (d := 4) (by omega) rfl
  have hb : bet r 4 = 2 * (1/r) * (3 - 4 * (1/r)) := by unfold bet; rw [hD]; push_cast; ring
  have bn : bet r 4 ≠ 0 := by rw [hb]; have : (0:ℝ) < 3 - 4 * (1/r) := by linarith
                              positivity
  have h1 := bq_x (by omega) rfl bn
  have h2 := bs_x (by omega) rfl bn
  have h3 := mm_x (by omega) rfl bn
  have h4 := mu_x (r := r) (by omega) rfl
  have h5 := xi_x (r := r) (d := 4) (by omega) rfl
  have h6 := kap_x (r := r) (d := 4) (by omega) rfl
  refine pos_of (c := c4) mat4 ?_ (fun t => ?_) ?_
  · generalize (1:ℝ)/r = x at x0 x1 x2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> simp only [Po.ev] <;> push_cast <;> first | linarith | nlinarith
  · exact ps_spec pos4 (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) t
  · unfold scR
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), h1, h2, h3, h4, h5, hs, hb, hD, r3]
    generalize (1:ℝ)/r = x at x0 x1 x2
    have n0 : 2 - x ≠ 0 := by linarith
    have n1 : 2 - x * 3 ≠ 0 := by linarith
    have n2 : 3 - x * 4 ≠ 0 := by linarith
    have n3 : 3 - 4 * x ≠ 0 := by linarith
    have n4 : 2 - 3 * x ≠ 0 := by linarith
    have n5 : 1 - x ≠ 0 := by linarith
    have n6 : 2 - 2 * x ≠ 0 := by linarith
    have n7 : 2 - 4 * x ≠ 0 := by linarith
    have n8 : 1 - 2 * x ≠ 0 := by linarith
    have m0 : 1 + x ≠ 0 := by linarith
    simp only [c4, Sc.map, Fr.ev, F4, dv, Po.ev, show (1 : Fr F4) = ⟨([1] : List ℤ), []⟩ from rfl,
      show (0 : Fr F4) = ⟨([] : List ℤ), []⟩ from rfl, wX, wts, Wt.map]
    rw [Sc.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals scal
    rw [show 2 - 2*x = 2*(1-x) by ring, show 2 - 4*x = 2*(1-2*x) by ring, show 1 - x*3 = 1 - 3*x by ring,
      show 2 - x*3 = 2 - 3*x by ring, inv_eq_one_div, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    ring

end
#print axioms pos_one
#print axioms pos_two
#print axioms pos_three
#print axioms pos_four
end Erdos1020.Tri
