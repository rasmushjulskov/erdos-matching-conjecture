import Erdos1020General.TriSum

/-! The master inequality: the forms of all positive degrees sum to at most the
negative of the part from the means. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type} [Fintype α] [DecidableEq α] {r d : ℕ}

theorem J_lin (R : Finset α) (s t : ℝ) (a b c : Finset α → ℝ) :
    J (s • a + t • b) c R R = s * J a c R R + t * J b c R R := by
  unfold J
  rw [← E_mul, ← E_mul, ← E_add]
  exact E_congr fun π => by rw [L_add, L_smul, L_smul]; ring

omit [Fintype α] [DecidableEq α] in
theorem scale_c {a b δ j : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : a/b * δ * (b/a * j) = δ * j := by
  field_simp

variable [LT α] (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R : Finset α} (hR : R.card = r)
  {g h : Finset α → ℝ} (F : Fam r g h) {A0 A1 A2 : Finset α} {u v : α}
  {zg zh zp zq zs zk : ℕ → Finset α → ℝ} (H : Setup r g h A0 A1 A2 u v zg zh zp zq zs zk)
include hN hr hR H F

theorem exL_le (sc : ∀ x y : α, x < y → zh 1 {y} ≤ zh 1 {x}) (w : Wt ℝ) (hd : d ∈ Icc 1 r) :
    exL g h r (insert u A0) A1 (insert v A2) zh d ≤ (scR w r d).kh * J (zg d) (zh d) R R := by
  have S := H.S
  unfold exL scR
  dsimp only
  split_ifs with e
  · subst e
    have t := upper_exchange hN hr F (H.hh 1) sc S.x S.c1 S.c2 S.x1 S.x2 S.d12 S.vx S.v1 S.v2
    have k : E (fun π => g (pl (insert u A0) π) * L (insert u A0) (zh 1) π) = J (zg 1) (zh 1) R R := by
      rw [← one_mul (J _ _ _ _)]
      exact (H.eg _ S.x).coef hN hr hR H.hg (gLL hN hr hR S.x) (mL hN hr hR S.x) le_rfl hr (H.hh 1)
    rw [k] at t
    have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have p : (0:ℝ) < 2*r-1 := by linarith
    have p' : (0:ℝ) < 3*r-1 := by linarith
    have q : 0 ≤ del r 1 := by
      unfold del
      refine mul_nonneg ?_ ?_ <;> rw [sub_nonneg, div_le_one (by linarith)] <;> push_cast <;> linarith
    have c : (2*r-1)/(3*r-1) * del r 1 * ((3*r-1)/(2*r-1) * J (zg 1) (zh 1) R R) =
        del r 1 * J (zg 1) (zh 1) R R := scale_c p.ne' p'.ne'
    have := mul_le_mul_of_nonneg_left t (mul_nonneg (div_pos p p').le q)
    rw [c] at this
    linarith
  · rw [zero_mul]

theorem master {m : Mom} (e0 : m = mom g h A0 A1 A2 u v)
    (sc : ∀ x y : α, x < y → zh 1 {y} ≤ zh 1 {x}) (w : Wt ℝ) (q1 : 0 < w.q1)
    (q2 : 0 < w.q2) (q3 : 0 < w.q3) (hI : 0 ≤ w.I) (hJ : 0 ≤ w.J) {u1 u2 u3 u4 : ℕ → Finset α → ℝ}
    (h1 : ∀ d, Harm d (u1 d)) (h2 : ∀ d, Harm d (u2 d)) (h3 : ∀ d, Harm d (u3 d)) (h4 : ∀ d, Harm d (u4 d)) :
    ∑ d ∈ Icc 1 r, form (prJ R) w (scR w r d)
      ⟨zg d, zh d, zp d, zq d, zs d, zk d, u1 d, u2 d, u3 d, u4 d⟩ ≤ - cst w m := by
  have S := H.S
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := singles hN hr hR F H e0
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := triples hN hr hR F H e0
  have a := part_gg hN hr hR F H e0 w q1 h1
  have b := part_gh hN hr hR F H e0 w q2 h2 h3 (fun d => rfl) (fun d => rfl)
  have c := part_hh hN hr hR F H e0 w q3 h4 (fun d => rfl) (fun d => rfl)
  have lo := lower_exchange hN hr hR F H.hg H.hh (m := m.g) (fun X hX π => by
    rw [show m.g = E fun π => g (pl X π) by subst e0; exact E_card g (by rw [hX, S.x])]
    exact H.eg X hX π) S.c1 S.x S.c2 S.x1.symm S.d12 S.x2
    S.v1 S.vx S.v2 (H.eh _ S.c1)
  have up : ∑ d ∈ Icc 1 r, exL g h r (insert u A0) A1 (insert v A2) zh d ≤
      ∑ d ∈ Icc 1 r, (scR w r d).kh * J (zg d) (zh d) R R :=
    sum_le_sum fun d hd => exL_le hN hr hR F H sc w hd
  have x1 : ∑ d ∈ Icc 1 r, (E (fun π => h (pl A1 π) * g (pl (insert u A0) π) * T A1 (zg d) π) -
        del r d * E (fun π => h (pl A1 π) * g (pl (insert u A0) π) * M r A1 (insert v A2) d (zg d) π)) =
      ∑ d ∈ Icc 1 r, exM g h r (insert u A0) A1 (insert v A2) zg d := by
    refine sum_congr rfl fun d _ => ?_
    unfold exM
    congr 1
    · exact E_congr fun π => by ring
    · congr 1; exact E_congr fun π => by ring
  have x2 : ∑ d ∈ Icc 1 r, (E (fun π => h (pl A1 π) * h (pl A2 π) * T A1 (zg d) π) -
        del r d * E (fun π => h (pl A1 π) * h (pl A2 π) * M r A1 (insert v (insert u A0)) d (zg d) π)) =
      ∑ d ∈ Icc 1 r, exM h h r A2 A1 (insert v (insert u A0)) zg d := by
    refine sum_congr rfl fun d _ => ?_
    unfold exM
    congr 1
    · exact E_congr fun π => by ring
    · congr 1; exact E_congr fun π => by ring
  rw [x1, x2] at lo
  have lo := mul_le_mul_of_nonneg_left lo hI
  have up := mul_le_mul_of_nonneg_left up hJ
  let y (d : ℕ) : Co (Finset α → ℝ) := ⟨zg d, zh d, zp d, zq d, zs d, zk d, u1 d, u2 d, u3 d, u4 d⟩
  rw [sum_congr rfl (g := fun d => fGG (prJ R) w (scR w r d) (y d)) fun d _ => by
    symm
    simp only [fGG, prJ, J_lin]
    rw [show dGG w (y d) = w.a3 • zh d + w.a4 • zg d from rfl]
    simp only [J_lin]
    dsimp only [scR, y]; ring] at a
  rw [sum_congr rfl (g := fun d => fGH (prJ R) w (scR w r d) (y d)) fun d _ => by
    symm
    simp only [fGH, prJ, J_lin]
    rw [show dGH w (scR w r d) (y d) =
        (w.b4 * del r d + -(w.J * (scR w r d).kap)) • zh d + w.b6 • zg d from rfl,
      show mGH w (scR w r d) (y d) = (bet r d * w.b5 + -(del r d * w.I)) • zg d from rfl]
    simp only [J_lin]
    generalize (scR w r d).kap = k
    dsimp only [scR, y]; ring] at b
  rw [sum_congr rfl (g := fun d => fHH (prJ R) w (scR w r d) (y d)) fun d _ => by
    symm
    simp only [fHH, prJ, J_lin]
    rw [show dHH w (scR w r d) (y d) = (w.c2 * del r d) • zh d + w.c4 • zg d from rfl,
      show mHH w (scR w r d) (y d) = (1/2 * (bet r d * w.c3 + -(del r d * w.I))) • zg d from rfl]
    simp only [J_lin]
    dsimp only [scR, y]; ring] at c
  have s' : ∑ d ∈ Icc 1 r, fSingle (prJ R) w (scR w r d) (y d) =
      w.fgg * ∑ d ∈ Icc 1 r, J (zg d) (zg d) R R + w.fgh * ∑ d ∈ Icc 1 r, del r d * J (zg d) (zh d) R R +
      w.fhh * ∑ d ∈ Icc 1 r, del r d * J (zh d) (zh d) R R +
      w.kgg * ∑ d ∈ Icc 1 r, rho r d * J (zg d) (zg d) R R +
      w.kgh * ∑ d ∈ Icc 1 r, del r d * rho r d * J (zg d) (zh d) R R +
      w.khh * ∑ d ∈ Icc 1 r, del r d ^ 2 * rho r d * J (zh d) (zh d) R R +
      w.same * ∑ d ∈ Icc 1 r, sig r d * J (zg d) (zg d) R R +
      w.spare * ∑ d ∈ Icc 1 r, (2 * del r d - 1) * rho r d * J (zg d) (zg d) R R -
      w.I * ∑ d ∈ Icc 1 r, del r d * J (zg d) (zh d) R R -
      w.J * ∑ d ∈ Icc 1 r, (scR w r d).kh * J (zg d) (zh d) R R := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [fSingle, prJ]
    generalize (scR w r d).kh = k
    dsimp only [scR, y]; ring
  have p' : ∑ d ∈ Icc 1 r, fPair (prJ R) w (scR w r d) (y d) =
      w.wggg * ∑ d ∈ Icc 1 r, (rho r d * J (zp d) (zg d) R R - 1 * J (zp d) (zp d) R R) +
      w.wggh * ∑ d ∈ Icc 1 r, (del r d * rho r d * J (zp d) (zh d) R R - 1 * J (zp d) (zq d) R R) +
      w.wghg * ∑ d ∈ Icc 1 r, (rho r d * J (zq d) (zg d) R R - 1 * J (zq d) (zp d) R R) +
      w.wghh * ∑ d ∈ Icc 1 r, (del r d * rho r d * J (zq d) (zh d) R R - 1 * J (zq d) (zq d) R R) +
      w.whgg * ∑ d ∈ Icc 1 r, (del r d * rho r d * J (zs d) (zg d) R R - del r d * J (zs d) (zs d) R R) +
      w.whgh * ∑ d ∈ Icc 1 r, (del r d ^ 2 * rho r d * J (zs d) (zh d) R R - del r d * J (zs d) (zk d) R R) +
      w.whhg * ∑ d ∈ Icc 1 r, (del r d * rho r d * J (zk d) (zg d) R R - del r d * J (zk d) (zs d) R R) +
      w.whhh * ∑ d ∈ Icc 1 r, (del r d ^ 2 * rho r d * J (zk d) (zh d) R R - del r d * J (zk d) (zk d) R R) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [fPair, prJ]
    dsimp only [scR, y]; ring
  change ∑ d ∈ Icc 1 r, form (prJ R) w (scR w r d) (y d) ≤ _
  simp only [form, sum_add_distrib]
  rw [s', p']
  unfold cst
  linear_combination a + b + c + lo + up + w.fgg * s1 + w.fgh * s2 + w.fhh * s3 + w.kgg * s4 +
    w.kgh * s5 + w.khh * s6 + w.same * s7 + w.spare * s8 + w.wggg * t1 + w.wggh * t2 + w.wghg * t3 +
    w.wghh * t4 + w.whgg * t5 + w.whgh * t6 + w.whhg * t7 + w.whhh * t8
#print axioms master
end Erdos1020.Tri
