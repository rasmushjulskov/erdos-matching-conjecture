import Erdos1020General.TriMixed

/-! The single, pair, and triple terms, and the sum of all parts. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type} [Fintype α] [DecidableEq α] {r d : ℕ}
variable [LT α] (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R : Finset α} (hR : R.card = r)
  {g h : Finset α → ℝ} (F : Fam r g h) {A0 A1 A2 : Finset α} {u v : α}
  {zg zh zp zq zs zk : ℕ → Finset α → ℝ} (H : Setup r g h A0 A1 A2 u v zg zh zp zq zs zk)

/-- The bilinear value used by the form in the analytic proof. -/
def prJ (R : Finset α) (c : ℝ) (a b : Finset α → ℝ) : ℝ := c * J a b R R

include hN hr hR H F

theorem singles {m : Mom} (e0 : m = mom g h A0 A1 A2 u v) :
    (m.g * m.g - m.g = - ∑ d ∈ Icc 1 r, J (zg d) (zg d) R R) ∧
    (m.g * m.h - m.h = - ∑ d ∈ Icc 1 r, del r d * J (zg d) (zh d) R R) ∧
    (m.h * m.h - m.h = - ∑ d ∈ Icc 1 r, del r d * J (zh d) (zh d) R R) ∧
    (m.g * m.g - m.gg = - ∑ d ∈ Icc 1 r, rho r d * J (zg d) (zg d) R R) ∧
    (m.g * m.h - m.gh = - ∑ d ∈ Icc 1 r, del r d * rho r d * J (zg d) (zh d) R R) ∧
    (m.h * m.h - m.hh = - ∑ d ∈ Icc 1 r, del r d ^ 2 * rho r d * J (zh d) (zh d) R R) ∧
    (m.g * m.g - m.same = - ∑ d ∈ Icc 1 r, sig r d * J (zg d) (zg d) R R) ∧
    (m.g * m.g - m.spare = - ∑ d ∈ Icc 1 r, (2 * del r d - 1) * rho r d * J (zg d) (zg d) R R) := by
  have S := H.S
  subst e0
  have cV : (insert v A0).card = r := by rw [card_insert_of_notMem S.v0, S.c0]
  have cU : (insert u A1).card = r := by rw [card_insert_of_notMem S.u1, S.c1]
  have gx := H.eg _ S.x
  have gy := H.eg _ S.y
  have h1 := H.eh _ S.c1
  have h2 := H.eh _ S.c2
  have g1 (Y : Finset α) (hY : Y.card = r) : E (fun π => g (pl Y π)) = (mom g h A0 A1 A2 u v).g :=
    E_card g (by rw [hY, S.x])
  have e2 : E (fun π => h (pl A2 π)) = (mom g h A0 A1 A2 u v).h :=
    E_card h (by have := S.c1; have := S.c2; omega)
  have o0 := gx.mul hN hr hR gx H.hg H.hg (gLL hN hr hR S.x) (mL hN hr hR S.x)
  have o1 := gy.mul hN hr hR h1 H.hg H.hh (fun _ _ _ _ a b _ hd _ he =>
    LT_in hN hr a b hd he hR S.y S.c1 (subset_insert _ _)) (mT hN hr hR S.c1)
  have o2 := h1.mul hN hr hR h1 H.hh H.hh (gTT hN hr hR S.c1) (mT hN hr hR S.c1)
  have o3 := gx.mul hN hr hR gy H.hg H.hg (gLL_off hN hr hR S.x S.y S.xy) (mL hN hr hR S.y)
  have o4 := gx.mul hN hr hR h1 H.hg H.hh (gLT_off hN hr hR S.x S.c1 S.x1) (mT hN hr hR S.c1)
  have o5 := h1.mul hN hr hR h2 H.hh H.hh (gTT_off hN hr hR S.c1 S.c2 S.d12) (mT hN hr hR S.c2)
  have o6 := gx.mul hN hr hR (H.eg _ cV) H.hg H.hg (κ := sig r) (fun d e c c' a b _ hd _ he =>
    J_same hN hr a b S.x cV hR (by
      rw [show insert u A0 ∩ insert v A0 = A0 by
        ext i; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨a | a, b | b⟩ <;> first | assumption | exact absurd (a.symm.trans b) S.uv
        · exact fun a => ⟨.inr a, .inr a⟩, S.c0])) (mL hN hr hR cV)
  have o7 := gx.mul hN hr hR (H.eg _ cU) H.hg H.hg (κ := fun d => (2 * del r d - 1) * rho r d)
    (fun d e c c' a b _ hd _ he => J_one hN hr b he S.x cU hR (by
      rw [show insert u A0 ∩ insert u A1 = {u} by
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨a | a, b | b⟩ <;> first | assumption | exact absurd b (disjoint_left.mp S.d01 a)
        · exact fun a => ⟨.inl a, .inl a⟩, card_singleton])) (mL hN hr hR cU)
  rw [g1 _ S.x] at o0 o3 o4 o6 o7
  rw [g1 _ S.y] at o1 o3
  rw [g1 _ cV] at o6
  rw [g1 _ cU] at o7
  rw [e2] at o5
  have p0 : E (fun π => g (pl (insert u A0) π) * g (pl (insert u A0) π)) = (mom g h A0 A1 A2 u v).g :=
    E_congr fun π => F.gsq _
  have p1 : E (fun π => g (pl (insert v A1) π) * h (pl A1 π)) = (mom g h A0 A1 A2 u v).h := by
    refine E_congr fun π => ?_
    rcases F.h01 (pl A1 π) with e | e
    · rw [e, mul_zero]
    · rw [pl_insert, F.up _ (by rw [card_pl]; exact S.c1) e _ (by simpa using S.v1), e, mul_one]
  have p2 : E (fun π => h (pl A1 π) * h (pl A1 π)) = (mom g h A0 A1 A2 u v).h :=
    E_congr fun π => F.hsq _
  rw [p0] at o0
  rw [p1] at o1
  rw [p2] at o2
  simp only [one_mul] at o0
  have w : E (fun π => h (pl A1 π)) = (mom g h A0 A1 A2 u v).h := rfl
  rw [w] at o1 o2 o4 o5
  replace o3 : (mom g h A0 A1 A2 u v).gg = _ := o3
  replace o4 : (mom g h A0 A1 A2 u v).gh = _ := o4
  replace o5 : (mom g h A0 A1 A2 u v).hh = _ := o5
  replace o6 : (mom g h A0 A1 A2 u v).same = _ := o6
  replace o7 : (mom g h A0 A1 A2 u v).spare = _ := o7
  exact ⟨by linear_combination -o0, by linear_combination -o1, by linear_combination -o2,
    by linear_combination -o3, by linear_combination -o4, by linear_combination -o5,
    by linear_combination -o6, by linear_combination -o7⟩

theorem triples {m : Mom} (e0 : m = mom g h A0 A1 A2 u v) :
    (m.gg * m.g - m.gg * m.gg = - ∑ d ∈ Icc 1 r, (rho r d * J (zp d) (zg d) R R - 1 * J (zp d) (zp d) R R)) ∧
    (m.gg * m.h - m.gg * m.gh =
      - ∑ d ∈ Icc 1 r, (del r d * rho r d * J (zp d) (zh d) R R - 1 * J (zp d) (zq d) R R)) ∧
    (m.gh * m.g - m.gh * m.gg = - ∑ d ∈ Icc 1 r, (rho r d * J (zq d) (zg d) R R - 1 * J (zq d) (zp d) R R)) ∧
    (m.gh * m.h - m.gh * m.gh =
      - ∑ d ∈ Icc 1 r, (del r d * rho r d * J (zq d) (zh d) R R - 1 * J (zq d) (zq d) R R)) ∧
    (m.gh * m.g - m.gh * m.gh =
      - ∑ d ∈ Icc 1 r, (del r d * rho r d * J (zs d) (zg d) R R - del r d * J (zs d) (zs d) R R)) ∧
    (m.gh * m.h - m.gh * m.hh =
      - ∑ d ∈ Icc 1 r, (del r d ^ 2 * rho r d * J (zs d) (zh d) R R - del r d * J (zs d) (zk d) R R)) ∧
    (m.hh * m.g - m.hh * m.gh =
      - ∑ d ∈ Icc 1 r, (del r d * rho r d * J (zk d) (zg d) R R - del r d * J (zk d) (zs d) R R)) ∧
    (m.hh * m.h - m.hh * m.hh =
      - ∑ d ∈ Icc 1 r, (del r d ^ 2 * rho r d * J (zk d) (zh d) R R - del r d * J (zk d) (zk d) R R)) := by
  have S := H.S
  subst e0
  have cb : A1.card = r-1 := by have := S.c1; omega
  have cc : A2.card = r-1 := by have := S.c2; omega
  have ep : Exp r (fun _ => L (insert u A0)) zp fun π =>
      g (pl (insert u A0) π) * out (insert v A1).card g (pl (insert u A0) π) := by
    rw [S.y]; exact H.ep _ S.x
  have eq : Exp r (fun _ => L (insert u A0)) zq fun π =>
      g (pl (insert u A0) π) * out A1.card h (pl (insert u A0) π) := by
    rw [cb]; exact H.eq _ S.x
  have es : Exp r (fun _ => T A1) zs fun π =>
      h (pl A1 π) * out (insert u A0).card g (pl A1 π) := by
    rw [S.x]; exact H.es _ S.c1
  have ek : Exp r (fun _ => T A1) zk fun π => h (pl A1 π) * out A2.card h (pl A1 π) := by
    rw [cc]; exact H.ek _ S.c1
  have gx := gLL hN hr hR S.x
  have mx := mL hN hr hR S.x
  have gt := gTT hN hr hR S.c1
  have mt := mT hN hr hR S.c1
  have x1 := gLL_off hN hr hR S.x S.y S.xy
  have x2 := gLT_off hN hr hR S.x S.c1 S.x1
  have x3 := Gr.symm hN hr hR x2
  have x4 := gTT_off hN hr hR S.c1 S.c2 S.d12
  have t1 := triple hN hr hR S.xy S.xy F.gsq H.hp H.hp H.hg ep ep (H.eg _ S.y) gx mx x1 (mL hN hr hR S.y)
  have t2 := triple hN hr hR S.xy S.x1 F.gsq H.hp H.hq H.hh ep eq (H.eh _ S.c1) gx mx x2 mt
  have t3 := triple hN hr hR S.x1 S.xy F.gsq H.hq H.hp H.hg eq ep (H.eg _ S.y) gx mx x1 (mL hN hr hR S.y)
  have t4 := triple hN hr hR S.x1 S.x1 F.gsq H.hq H.hq H.hh eq eq (H.eh _ S.c1) gx mx x2 mt
  have t5 := triple hN hr hR S.x1.symm S.x1.symm F.hsq H.hs H.hs H.hg es es (H.eg _ S.x) gt mt x3 mx
  have t6 := triple hN hr hR S.x1.symm S.d12 F.hsq H.hs H.hk H.hh es ek (H.eh _ S.c2) gt mt x4
    (mT hN hr hR S.c2)
  have t7 := triple hN hr hR S.d12 S.x1.symm F.hsq H.hk H.hs H.hg ek es (H.eg _ S.x) gt mt x3 mx
  have t8 := triple hN hr hR S.d12 S.d12 F.hsq H.hk H.hk H.hh ek ek (H.eh _ S.c2) gt mt x4
    (mT hN hr hR S.c2)
  have g1 : E (fun π => g (pl (insert v A1) π)) = (mom g h A0 A1 A2 u v).g :=
    E_card g (by rw [S.y, S.x])
  have e2 : E (fun π => h (pl A2 π)) = (mom g h A0 A1 A2 u v).h := E_card h (by rw [cb, cc])
  have sw : E (fun π => h (pl A1 π) * g (pl (insert u A0) π)) = (mom g h A0 A1 A2 u v).gh :=
    E_congr fun π => mul_comm _ _
  rw [g1] at t1 t3
  rw [e2] at t6 t8
  rw [sw] at t5 t6 t7
  exact ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩
#print axioms singles
#print axioms triples
end Erdos1020.Tri
