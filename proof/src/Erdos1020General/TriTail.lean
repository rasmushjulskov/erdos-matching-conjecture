import Erdos1020General.TriDegrees
import Erdos1020General.TriHighData

/-! The form is nonnegative in every degree from five on. The scalar `R` and the
reciprocal quantities are moved to the ends of their ranges, where two matrices remain. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {r d : ℕ}

/-- Without the degree-one exchange the form is affine in `R`, `bq`, `bs`, `R * mm`. -/
theorem form_affine (w : Wt ℝ) (D R bt sig bq bs mm mu xi s1 s2 s3 b1 b2 θ : ℝ) (e : R = (2*θ-1)/32)
    (y : Co ℝ) :
    form rpr w ⟨1, 1/2, D, R, bt, sig, bq, bs, mm, mu, xi, 0, 0, s1, s2, s3⟩ y =
      (1-θ) * form rpr w ⟨1, 1/2, D, -1/32, bt, sig, b1, b2, 0, mu, xi, 0, 0, s1, s2, s3⟩ y +
      θ * form rpr w ⟨1, 1/2, D, 1/32, bt, sig, b1, b2, 1, mu, xi, 0, 0, s1, s2, s3⟩ y +
      s2 * (b1 - bq) * (bt * w.b5 + -(D * w.I))^2 * y.g^2 +
      2 * s3 * (b2 + θ/32 - bs - R * mm) * (1/2 * (bt * w.c3 + -(D * w.I)))^2 * y.g^2 := by
  subst e
  unfold form
  have a : ∀ (t1 t2 t3 t4 t5 a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 e1 e2 : ℝ),
      t1 = (1-θ)*a1 + θ*b1 → t2 = (1-θ)*a2 + θ*b2 → t3 = (1-θ)*a3 + θ*b3 → t4 = (1-θ)*a4 + θ*b4 + e1 →
      t5 = (1-θ)*a5 + θ*b5 + e2 → t1+t2+t3+t4+t5 = (1-θ)*(a1+a2+a3+a4+a5) + θ*(b1+b2+b3+b4+b5) + e1 + e2 := by
    intros; subst_vars; ring
  refine a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · simp only [fSingle, rpr]; ring
  · simp only [fPair, rpr]; ring
  · simp only [fGG, dGG, rpr, smul_eq_mul]; ring
  · simp only [fGH, dGH, mGH, rpr, smul_eq_mul]; ring
  · simp only [fHH, dHH, mHH, rpr, smul_eq_mul]; ring

theorem rho_half (h3 : 3 ≤ d) (hd : d ≤ r) : |rho r d| ≤ 1/2^d := by
  have hr : 1 ≤ r := by omega
  obtain ⟨-, x0, x1⟩ := rx (r := r) hr rfl
  induction d, h3 using Nat.le_induction with
  | base =>
    obtain ⟨x0, x1⟩ := x_le hd
    have r0 := rho_x (r := r) (d := 0) hr rfl (by omega)
    have r1 := rho_x (r := r) (d := 1) hr rfl (by omega)
    have r2 := rho_x (r := r) (d := 2) hr rfl (by omega)
    rw [rho_zero] at r0
    rw [r0] at r1
    rw [r1] at r2
    norm_num only at r2
    rw [r2]
    generalize (1:ℝ)/r = x at x0 x1
    have n0 : 0 < 2 - x := by linarith
    have n1 : 0 < 1 - x := by linarith
    have n2 : 0 < 2 - 3*x := by linarith
    have n3 : 0 ≤ 1 - 2*x := by linarith
    rw [show -(-(-1 * ((1 - 0*x)/(2 - 1*x))) * ((1 - 1*x)/(2 - 2*x))) * ((1 - 2*x)/(2 - 3*x)) =
      -((1 - 2*x)/(2*(2-x)*(2-3*x))) by
        rw [show 2 - 2*x = 2*(1-x) by ring, show 1 - 1*x = 1 - x by ring, show 2 - 1*x = 2 - x by ring]
        field_simp; try ring]
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg x]
  | succ d h i =>
    have i := i (by omega)
    rw [rho_x hr rfl hd, abs_mul, abs_neg]
    have q : ((d:ℝ)+1) * (1/r) ≤ 1 := by
      rw [mul_one_div, div_le_one (by exact_mod_cast (by omega : 0 < r))]; exact_mod_cast hd
    have q3 : (3:ℝ) ≤ d := by exact_mod_cast h
    generalize (1:ℝ)/r = x at *
    have a : |(1 - d*x) / (2 - (d+1)*x)| ≤ 1/2 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    calc _ ≤ 1/2^d * (1/2) := mul_le_mul i a (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

abbrev vzz (x D : ℝ) : Pzz → ℝ := Po.ev (vz D) x
theorem ev_zz (x D : ℝ) : IsEv (vzz x D) := Po.isEv (ev_z D) x
theorem zii_spec {x D : ℝ} (q : Pzz) (h : zii q = true) : vzz x D q = 0 := by
  change List Pz at q
  induction q with
  | nil => rfl
  | cons a p i =>
    simp only [zii, List.all_cons, Bool.and_eq_true] at h
    show vz D a + x * Po.ev (vz D) x p = 0
    rw [show vz D a = 0 from zi_spec a h.1, show Po.ev (vz D) x p = 0 from i h.2]; simp
theorem sm_z (D : ℝ) (a : ℤ) (c : Pz) : vz D (Zs.sm a c) = a * vz D c := by
  change List ℤ at c
  induction c with
  | nil => show (0:ℝ) = a * 0; ring
  | cons b p i =>
    show ((a*b : ℤ):ℝ) + D * vz D (Zs.sm a (show Pz from p)) = a * ((b:ℝ) + D * vz D p)
    rw [i]; push_cast; ring
theorem col_spec {n k : ℕ} {N} (s : col n N k = true) (k8 : k < 8) {x D : ℝ} (x0 : 0 ≤ x)
    (h1 : (k:ℝ) ≤ 8 * D) (h2 : 8 * D ≤ k + 1) (h3 : 40 * x ≤ 8 - k) (t) : 0 ≤ qv (vzz x D) N t := by
  refine seg_spec (ev_z D) (sm_z D) (fun M m t => ps_spec m (by norm_num) (by omega) (x := D)
    (by push_cast; exact h1) (by push_cast; exact h2) t) s (by norm_num) (by omega) ?_ ?_ t
  · push_cast; linarith
  · push_cast; linarith

theorem emb2_x (x D : ℝ) : (emb2 wts).map (Fr.ev F5 (vzz x D)) = wX x := by
  have one (p : List ℤ) : Fr.ev F5 (vzz x D) ⟨lift2 p, []⟩ = vz x p := by
    unfold Fr.ev; rw [Fr.dv_nil, div_one]
    induction p with
    | nil => rfl
    | cons a p i =>
      show ((a:ℝ) + D * 0) + x * vzz x D (lift2 p) = (a:ℝ) + x * vz x p
      rw [i]; ring
  simp only [emb2, wX, Wt.map, one]

/-- The four scalars that depend on the weights and the rest at the ends of the ranges. -/
def cE (x D R m : ℝ) : Sc ℝ := ⟨1, 1/2, D, R, 1-D, (2*D-x)/(2-x), (3-D)/(15*(2-x)),
  (3-D)*(1-x)/(15*(2-x)*(1+x)), m, (1-x)/(1+x), (x+(2*D-x)/(2-x))/(1+x), 0, 0,
  1/(4*(wX x).q1), 1/(4*(wX x).q2), 1/(4*(wX x).q3)⟩

theorem l1 (x D : ℝ) (a : List ℤ) : Po.ev (vz D) x [a] = Po.ev zr D a := by
  show vz D a + x * 0 = _; rw [mul_zero, add_zero]
theorem l2 (x D : ℝ) (a b : List ℤ) : Po.ev (vz D) x [a, b] = Po.ev zr D a + x * Po.ev zr D b := by
  show vz D a + x * (vz D b + x * 0) = _; rw [mul_zero, add_zero]
theorem l3 (x D : ℝ) (a b c : List ℤ) :
    Po.ev (vz D) x [a, b, c] = Po.ev zr D a + x * (Po.ev zr D b + x * Po.ev zr D c) := by
  show vz D a + x * (vz D b + x * (vz D c + x * 0)) = _; rw [mul_zero, add_zero]
theorem c5_x {x D : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/5) (s m : ℤ) :
    (c5 s m).map (Fr.ev F5 (vzz x D)) = cE x D (s/32) m := by
  have n0 : 2 - x ≠ 0 := by linarith
  have m0 : 1 + x ≠ 0 := by linarith
  unfold cE
  simp only [c5, Sc.map, Fr.ev, F5, dv, show (1 : Fr F5) = ⟨([([1] : List ℤ)] : List Pz), []⟩ from rfl,
      show (0 : Fr F5) = ⟨([] : List Pz), []⟩ from rfl, wX, wts, Wt.map, l1, l2, l3, show Po.ev (vz D) x [] = 0 from rfl]
  simp only [Po.ev]
  rw [Sc.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals scal

theorem f5_x (x D : ℝ) : f5.map (Fr.ev F5 (vzz x D)) = ⟨0, 1, 1, 1⟩ := by
  have a : Fr.ev F5 (vzz x D) 1 = 1 := by
    show vzz x D 1 / dv _ F5 [] = 1
    rw [(ev_zz x D).one, Fr.dv_nil, div_one]
  have b : Fr.ev F5 (vzz x D) 0 = 0 := by
    show vzz x D 0 / _ = 0
    rw [(ev_zz x D).zero, zero_div]
  simp only [f5, Fre.map, a, b]

theorem end_pos {x D : ℝ} (x0 : 0 ≤ x) (D0 : 0 ≤ D) (t : 5 * x ≤ 1 - D) (y : Co ℝ) :
    0 ≤ form rpr (wX x) (cE x D (-1/32) 0) (fill (wX x) (cE x D (-1/32) 0) ⟨0, 1, 1, 1⟩ y) ∧
    0 ≤ form rpr (wX x) (cE x D (1/32) 1) (fill (wX x) (cE x D (1/32) 1) ⟨0, 1, 1, 1⟩ y) := by
  have x1 : x ≤ 1/5 := by linarith
  have pF : ∀ f ∈ F5, 0 < vzz x D f := by
    intro f hf
    have q : ([[2]] : List Pz) = f ∨ ([[2],[-1]] : List Pz) = f ∨ ([[1],[1]] : List Pz) = f ∨
        ([[32]] : List Pz) = f ∨ ([[15]] : List Pz) = f ∨ ([[3436]] : List Pz) = f ∨
        ([[32086]] : List Pz) = f ∨ ([[12802]] : List Pz) = f := by
      repeat first
        | (rcases List.mem_cons.mp hf with h | hf; · subst h; simp)
        | exact absurd hf List.not_mem_nil
    rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [vzz, l1, l2] <;> simp only [Po.ev] <;> push_cast <;> linarith
  have cols : (∀ t, 0 ≤ qv (vzz x D) n5q t) ∧ ∀ t, 0 ≤ qv (vzz x D) n5p t := by
    have go (k : ℕ) (k8 : k < 8) (a : (k:ℝ) ≤ 8*D) (b : 8*D ≤ k+1) (sp : col 9 n5p k = true)
        (sq : col 9 n5q k = true) : (∀ t, 0 ≤ qv (vzz x D) n5q t) ∧ ∀ t, 0 ≤ qv (vzz x D) n5p t :=
      ⟨col_spec sq k8 x0 a b (by linarith), col_spec sp k8 x0 a b (by linarith)⟩
    rcases le_total (8*D) 1 with h1 | h1
    · exact go 0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith) pos5p0 pos5q0
    rcases le_total (8*D) 2 with h2 | h2
    · exact go 1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith) pos5p1 pos5q1
    rcases le_total (8*D) 3 with h3 | h3
    · exact go 2 (by norm_num) (by push_cast; linarith) (by push_cast; linarith) pos5p2 pos5q2
    rcases le_total (8*D) 4 with h4 | h4
    · exact go 3 (by norm_num) (by push_cast; linarith) (by push_cast; linarith) pos5p3 pos5q3
    rcases le_total (8*D) 5 with h5 | h5
    · exact go 4 (by norm_num) (by push_cast; linarith) (by push_cast; linarith) pos5p4 pos5q4
    rcases le_total (8*D) 6 with h6 | h6
    · exact go 5 (by norm_num) (by push_cast; linarith) (by push_cast; linarith) pos5p5 pos5q5
    rcases le_total (8*D) 7 with h7 | h7
    · exact go 6 (by norm_num) (by push_cast; linarith) (by push_cast; linarith) pos5p6 pos5q6
    · exact go 7 (by norm_num) (by push_cast; linarith) (by push_cast; linarith) pos5p7 pos5q7
  constructor
  · have := form_pos (ev_zz x D) pF zii_spec mat5q cols.1 y
    rw [emb2_x, c5_x x0 x1, f5_x] at this
    simpa using this
  · have := form_pos (ev_zz x D) pF zii_spec mat5p cols.2 y
    rw [emb2_x, c5_x x0 x1, f5_x] at this
    simpa using this

theorem pos_tail (h5 : 5 ≤ d) (hd : d ≤ r) : Pos r d := by
  have hr : 1 ≤ r := by omega
  obtain ⟨-, x0, x1⟩ := rx (r := r) hr rfl
  have ro := (rho_half (by omega) hd).trans (show (1:ℝ)/2^d ≤ 1/32 by
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h5))
  rw [abs_le] at ro
  have y1 : (d:ℝ) * (1/r) ≤ 1 := by
    rw [mul_one_div, div_le_one (by exact_mod_cast (by omega : 0 < r))]; exact_mod_cast hd
  have y5 : 5 * (1/r) ≤ (d:ℝ) * (1/r) := mul_le_mul_of_nonneg_right (by exact_mod_cast h5) x0.le
  have hD := del_x (r := r) (d := d) hr rfl
  have hb : bet r d = d * (1/r) * (3 - d * (1/r)) / 2 := by unfold bet; rw [hD]; ring
  have bn : bet r d ≠ 0 := (bet_pos (by omega) hd).ne'
  have h1 := bq_x hr rfl bn
  have h2 := bs_x hr rfl bn
  have h3 := mm_x hr rfl bn
  have h4 := mu_x (r := r) hr rfl
  have h5 := xi_x (r := r) (d := d) hr rfl
  have h6 := sig_x (r := r) (d := d) hr rfl
  refine ⟨⟨0, 1, 1, 1⟩, fun y => ?_⟩
  have eS : scR (wX (1/r)) r d = ⟨1, 1/2, del r d, rho r d, 1 - del r d, (2*del r d-1/r)/(2-1/r), bq r d,
      bs r d, mm r d, (1-1/r)/(1+1/r), (1/r+(2*del r d-1/r)/(2-1/r))/(1+1/r), 0, 0,
      1/(4*(wX (1/r)).q1), 1/(4*(wX (1/r)).q2), 1/(4*(wX (1/r)).q3)⟩ := by
    unfold scR
    rw [ite_eq_right (by omega), ite_eq_right (by omega), h4, h5, h6]; rfl
  rw [eS, h1, h2]
  have q1 : 0 < (wX (1/r)).q1 := by simp [wX, wts, Wt.map, vz, Po.ev]
  have q2 : 0 < (wX (1/r)).q2 := by simp [wX, wts, Wt.map, vz, Po.ev]
  have q3 : 0 < (wX (1/r)).q3 := by simp [wX, wts, Wt.map, vz, Po.ev]
  have m1 : 0 ≤ mm r d ∧ mm r d ≤ 1 := by
    rw [h3, sub_nonneg, hb]
    generalize (1:ℝ)/r = x at *
    generalize (d:ℝ) * x = z at *
    have p : 0 < z * (3-z) / 2 := by
      have : 0 < 3 - z := by linarith
      have : 0 < z := by linarith
      positivity
    refine ⟨?_, by linarith [show 0 ≤ 2*x / ((1+x) * (z * (3-z) / 2)) by positivity]⟩
    rw [div_le_one (by positivity)]
    nlinarith
  have D0 : 0 ≤ del r d ∧ 5 * (1/r) ≤ 1 - del r d ∧ 0 < bet r d ∧
      15 * (1/r) ≤ (3 - del r d) * bet r d := by
    refine ⟨?_, ?_, bet_pos (by omega) hd, ?_⟩
    · rw [hD]; exact mul_nonneg (by linarith) (by linarith)
    · rw [hD]; generalize (1:ℝ)/r = x at *; generalize (d:ℝ) * x = z at *; nlinarith
    · rw [hb, hD]; generalize (1:ℝ)/r = x at *; generalize (d:ℝ) * x = z at *
      have k : 0 ≤ z * ((3-z)^2 - 4) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith
  obtain ⟨D0, Dx, bp, bD⟩ := D0
  have x2 : 1/(r:ℝ) ≤ 1/5 := by linarith
  generalize del r d = D at *
  generalize rho r d = P at *
  generalize bet r d = b at *
  generalize mm r d = m at *
  clear h1 h2 h3 h4 h5 h6 hb hD eS bn y1 y5
  generalize (1:ℝ)/r = x at *
  have n0 : 0 < 2 - x := by linarith
  have k1 : x / (b * (2-x)) ≤ (3-D)/(15*(2-x)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have k2 : x * (1-x) / ((1+x) * (2-x) * b) ≤ (3-D)*(1-x)/(15*(2-x)*(1+x)) := by
    have a : x * (1-x) / ((1+x) * (2-x) * b) = x / (b * (2-x)) * ((1-x)/(1+x)) := by field_simp
    have a' : (3-D)*(1-x)/(15*(2-x)*(1+x)) = (3-D)/(15*(2-x)) * ((1-x)/(1+x)) := by field_simp
    rw [a, a']
    exact mul_le_mul_of_nonneg_right k1 (div_nonneg (by linarith) (by linarith))
  have k3 : P * m ≤ (32*P+1)/2/32 := by
    rcases le_total P 0 with p | p
    · have := mul_nonpos_of_nonpos_of_nonneg p m1.1; linarith [ro.1]
    · have := mul_le_mul_of_nonneg_left m1.2 p; linarith [ro.2]
  obtain ⟨e1, e2⟩ := end_pos x0.le D0 Dx y
  rw [form_affine _ _ _ _ _ _ _ _ _ _ _ _ _ ((3-D)/(15*(2-x))) ((3-D)*(1-x)/(15*(2-x)*(1+x)))
    ((32*P+1)/2) (by ring)]
  have g1 : 0 ≤ 1/(4*(wX x).q2) := by positivity
  have g2 : 0 ≤ 1/(4*(wX x).q3) := by positivity
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by linarith [ro.2]) e1)
    (mul_nonneg (by linarith [ro.1]) e2)) ?_) ?_
  · exact mul_nonneg (mul_nonneg (mul_nonneg g1 (by linarith)) (sq_nonneg _)) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)) (sq_nonneg _)

/-- Every positive degree. -/
theorem pos_all (hr : 3 ≤ r) (h0 : 1 ≤ d) (hd : d ≤ r) : Pos r d := by
  rcases Nat.lt_or_ge d 5 with h | h
  · interval_cases d
    · exact pos_one hr
    · exact pos_two hr
    · exact pos_three hr
    · exact pos_four hr hd
  · exact pos_tail h hd
#print axioms pos_all
end Erdos1020.Tri
