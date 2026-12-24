import Erdos1020General.TriMoments
import Erdos1020General.TriLinear

/-! The sum of the forms over the positive degrees is at most the negative of
the part from the means. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type} [Fintype α] [DecidableEq α] {r d : ℕ}

def pr0 (c u v : ℝ) : ℝ := c * (u * v)

/-- The scalars of degree `d` at rank `r`. -/
def scR (w : Wt ℝ) (r d : ℕ) : Sc ℝ where
  one := 1
  half := 1/2
  D := del r d
  R := rho r d
  bt := bet r d
  sig := sig r d
  bq := bq r d
  bs := bs r d
  mm := mm r d
  mu := mu r
  xi := xi r d
  kap := if d = 1 then (2*r-1)/(3*r-1) * del r d else 0
  kh := if d = 1 then del r d / 2 else 0
  s1 := 1/(4*w.q1)
  s2 := 1/(4*w.q2)
  s3 := 1/(4*w.q3)

theorem T_add (A : Finset α) (c c' : Finset α → ℝ) (π) : T A (c+c') π = T A c π + T A c' π := by
  simp only [T, L_add, sum_add_distrib, add_div]
theorem T_smul (a : ℝ) (A : Finset α) (c : Finset α → ℝ) (π) : T A (a • c) π = a * T A c π := by
  simp only [T, L_smul, ← mul_sum, mul_div_assoc]
theorem U_add (A : Finset α) (c c' : Finset α → ℝ) (π) : U A (c+c') π = U A c π + U A c' π := by
  simp only [U, L_add, sum_add_distrib, add_div]
theorem U_smul (a : ℝ) (A : Finset α) (c : Finset α → ℝ) (π) : U A (a • c) π = a * U A c π := by
  simp only [U, L_smul, ← mul_sum, mul_div_assoc]
theorem P_smul (a : ℝ) (A C : Finset α) (c : Finset α → ℝ) (π) : P A C (a • c) π = a * P A C c π := by
  simp only [P, L_smul, ← mul_sum, mul_div_assoc]
theorem M_smul (a : ℝ) (A C : Finset α) (c : Finset α → ℝ) (π) :
    M r A C d (a • c) π = a * M r A C d c π := by
  simp only [M, P_smul, T_smul]; ring

theorem E_two (q : Equiv.Perm α → ℝ) (a b : ℝ) (X Y : Equiv.Perm α → ℝ) :
    E (fun π => q π * (a * X π + b * Y π)) = a * E (fun π => q π * X π) + b * E (fun π => q π * Y π) := by
  rw [← E_mul, ← E_mul, ← E_add]; exact E_congr fun π => by ring
theorem E_one (q : Equiv.Perm α → ℝ) (a : ℝ) (X : Equiv.Perm α → ℝ) :
    E (fun π => q π * (a * X π)) = a * E (fun π => q π * X π) := by
  rw [← E_mul]; exact E_congr fun π => by ring

/-- All data of the analytic proof. -/
structure Setup (r : ℕ) (g h : Finset α → ℝ) (A0 A1 A2 : Finset α) (u v : α)
    (zg zh zp zq zs zk : ℕ → Finset α → ℝ) : Prop where
  S : Slots r A0 A1 A2 u v
  hg : ∀ d, Harm d (zg d)
  hh : ∀ d, Harm d (zh d)
  hp : ∀ d, Harm d (zp d)
  hq : ∀ d, Harm d (zq d)
  hs : ∀ d, Harm d (zs d)
  hk : ∀ d, Harm d (zk d)
  eg : ∀ X : Finset α, X.card = r → Exp r (fun _ => L X) zg fun π => g (pl X π)
  eh : ∀ A : Finset α, A.card + 1 = r → Exp r (fun _ => T A) zh fun π => h (pl A π)
  ep : ∀ X : Finset α, X.card = r → Exp r (fun _ => L X) zp fun π => g (pl X π) * out r g (pl X π)
  eq : ∀ X : Finset α, X.card = r → Exp r (fun _ => L X) zq fun π => g (pl X π) * out (r-1) h (pl X π)
  es : ∀ A : Finset α, A.card + 1 = r → Exp r (fun _ => T A) zs fun π => h (pl A π) * out r g (pl A π)
  ek : ∀ A : Finset α, A.card + 1 = r → Exp r (fun _ => T A) zk fun π => h (pl A π) * out (r-1) h (pl A π)

variable [LT α] (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R : Finset α} (hR : R.card = r)
  {g h : Finset α → ℝ} (F : Fam r g h) {A0 A1 A2 : Finset α} {u v : α}
  {zg zh zp zq zs zk : ℕ → Finset α → ℝ} (H : Setup r g h A0 A1 A2 u v zg zh zp zq zs zk)
include F in
theorem Fam.gsq (X : Finset α) : g X * g X = g X := by
  rcases F.g01 X with e | e <;> rw [e] <;> norm_num
include F in
theorem Fam.hsq (X : Finset α) : h X * h X = h X := by
  rcases F.h01 X with e | e <;> rw [e] <;> norm_num

include hN hr hR H

/-- Coefficients of the three pairs on their own rows. -/
theorem Setup.cp {X Y : Finset α} (hX : X.card = r) (hY : Y.card = r) (dis : Disjoint X Y) (h0 : 1 ≤ d)
    (hd : d ≤ r) {a : Finset α → ℝ} (ha : Harm d a) :
    E (fun π => g (pl X π) * g (pl Y π) * L X a π) = J (zp d) a R R := by
  rw [← one_mul (J _ _ _ _)]
  exact pair_coef hN hr hR (D := fun _ => L X) dis H.hp (by rw [hY]; exact H.ep X hX) (gLL hN hr hR hX)
    (mL hN hr hR hX) (fun c => ⟨inc c, fun _ => rfl⟩) h0 hd ha
theorem Setup.cq {X B : Finset α} (hX : X.card = r) (hB : B.card + 1 = r) (dis : Disjoint X B) (h0 : 1 ≤ d)
    (hd : d ≤ r) {a : Finset α → ℝ} (ha : Harm d a) :
    E (fun π => g (pl X π) * h (pl B π) * L X a π) = J (zq d) a R R := by
  rw [← one_mul (J _ _ _ _)]
  exact pair_coef hN hr hR (D := fun _ => L X) dis H.hq
    (by rw [show B.card = r-1 by omega]; exact H.eq X hX) (gLL hN hr hR hX)
    (mL hN hr hR hX) (fun c => ⟨inc c, fun _ => rfl⟩) h0 hd ha
theorem T_loc {A : Finset α} (c : Finset α → ℝ) :
    ∃ φ : Finset α → ℝ, ∀ π, T A c π = φ (pl A π) :=
  ⟨fun S => (∑ i ∈ Sᶜ, inc c (insert i S)) / Sᶜ.card, fun π => by
    beta_reduce
    unfold T L; rw [← pl_compl, sum_pl, card_pl]; simp only [pl_insert]⟩
theorem Setup.cs {X B : Finset α} (hX : X.card = r) (hB : B.card + 1 = r) (dis : Disjoint X B) (h0 : 1 ≤ d)
    (hd : d ≤ r) {a : Finset α → ℝ} (ha : Harm d a) :
    E (fun π => g (pl X π) * h (pl B π) * T B a π) = del r d * J (zs d) a R R := by
  rw [E_congr (Y := fun π => h (pl B π) * g (pl X π) * T B a π) fun π => by ring]
  exact pair_coef hN hr hR (D := fun _ => T B) dis.symm H.hs (by rw [hX]; exact H.es B hB)
    (gTT hN hr hR hB) (mT hN hr hR hB) (T_loc hN hr hR H) h0 hd ha
theorem Setup.ck {A B : Finset α} (hA : A.card + 1 = r) (hB : B.card + 1 = r) (dis : Disjoint A B) (h0 : 1 ≤ d)
    (hd : d ≤ r) {a : Finset α → ℝ} (ha : Harm d a) :
    E (fun π => h (pl A π) * h (pl B π) * T A a π) = del r d * J (zk d) a R R :=
  pair_coef hN hr hR (D := fun _ => T A) dis H.hk
    (by rw [show B.card = r-1 by omega]; exact H.ek A hA)
    (gTT hN hr hR hA) (mT hN hr hR hA) (T_loc hN hr hR H) h0 hd ha

include F
/-- The upper pair. -/
theorem part_gg {m : Mom} (e0 : m = mom g h A0 A1 A2 u v) (w : Wt ℝ) (q1 : 0 < w.q1) {u1 : ℕ → Finset α → ℝ} (hu : ∀ d, Harm d (u1 d)) :
    ∑ d ∈ Icc 1 r, (w.a1 * J (zg d) (zp d) R R + w.a2 * del r d * J (zh d) (zp d) R R
      - 2 * J (u1 d) (zp d) R R - 1/(4*w.q1) * (2 * (1 + rho r d) * J (u1 d) (u1 d) R R +
        4 * del r d * rho r d * J (u1 d) (w.a3 • zh d + w.a4 • zg d) R R +
        del r d * J (w.a3 • zh d + w.a4 • zg d) (w.a3 • zh d + w.a4 • zg d) R R)) ≤
    - ((w.a1 * (m.gg * m.g - m.gg) + w.a2 * (m.gg * m.h - m.a2) + w.a3 * (m.gg * m.h - m.a3) +
      w.a4 * (m.gg * m.g - m.a4)) + w.q1 * (m.gg * m.gg - m.gg)) := by
  have S := H.S
  subst e0
  set m := mom g h A0 A1 A2 u v
  let X := insert u A0
  let Y := insert v A1
  let q : Equiv.Perm α → ℝ := fun π => g (pl X π) * g (pl Y π)
  have eC : A2ᶜ = X ∪ Y := by
    symm
    refine eq_of_subset_of_card_le (subset_compl_iff_disjoint_left.mpr
      (disjoint_union_right.mpr ⟨S.x2.symm, S.y2.symm⟩)) ?_
    rw [out_card hN hr S.c2, card_union_of_disjoint S.xy, S.x, S.y]; omega
  have hC (d) : Harm d (w.a3 • zh d + w.a4 • zg d) := ((H.hh d).smul _).add ((H.hg d).smul _)
  let B : ℕ → ℝ := fun d => E (fun π => q π * L X (u1 d) π) + E (fun π => q π * L Y (u1 d) π) +
        E (fun π => q π * T A2 (w.a3 • zh d + w.a4 • zg d) π)
  let G : ℕ → ℝ := fun d => 2 * (1 + rho r d) * J (u1 d) (u1 d) R R +
        4 * del r d * rho r d * J (u1 d) (w.a3 • zh d + w.a4 • zg d) R R +
        del r d * J (w.a3 • zh d + w.a4 • zg d) (w.a3 • zh d + w.a4 • zg d) R R
  have b : 0 ≤ w.q1 * (m.gg - m.gg ^ 2) + ∑ d ∈ Icc 1 r, B d + 1/(4*w.q1) * ∑ d ∈ Icc 1 r, G d :=
    gg_bound hN hr hR hu hC q (fun π => by
      simp only [q]; linear_combination (g (pl Y π))^2 * F.gsq (pl X π) + g (pl X π) * F.gsq (pl Y π))
    q1 (show 4 * w.q1 * (1/(4*w.q1)) = 1 by field_simp) S.x S.y S.c2 S.xy S.x2 S.y2
  have t1 : m.gg = m.gg * m.g + ∑ d ∈ Icc 1 r, E (fun π => q π * L X (zg d) π) := by
    refine Eq.trans ?_ ((H.eg X S.x).test q)
    exact E_congr fun π => by simp only [q]; linear_combination - g (pl Y π) * F.gsq (pl X π)
  have t2 : m.a2 = m.gg * m.h + ∑ d ∈ Icc 1 r, E (fun π => q π * T A0 (zh d) π) := by
    rw [show m.h = E fun π => h (pl A0 π) from E_card h (by have := S.c0; have := S.c1; omega)]
    exact (H.eh A0 S.c0).test q
  have t3 : m.a3 = m.gg * m.h + ∑ d ∈ Icc 1 r, E (fun π => q π * T A2 (zh d) π) := by
    rw [show m.h = E fun π => h (pl A2 π) from E_card h (by have := S.c2; have := S.c1; omega)]
    exact (H.eh A2 S.c2).test q
  have cU : (insert u A2).card = r := by rw [card_insert_of_notMem S.u2, S.c2]
  have t4 : m.a4 = m.gg * m.g + ∑ d ∈ Icc 1 r, E (fun π => q π * L (insert u A2) (zg d) π) := by
    rw [show m.g = E fun π => g (pl (insert u A2) π) from E_card g (by rw [S.x, cU])]
    exact (H.eg _ cU).test q
  have e (d) (hd : d ∈ Icc 1 r) : w.a1 * J (zg d) (zp d) R R + w.a2 * del r d * J (zh d) (zp d) R R
      - 2 * J (u1 d) (zp d) R R - 1/(4*w.q1) * G d =
      w.a1 * E (fun π => q π * L X (zg d) π) + w.a2 * E (fun π => q π * T A0 (zh d) π) +
      w.a3 * E (fun π => q π * T A2 (zh d) π) + w.a4 * E (fun π => q π * L (insert u A2) (zg d) π) -
      B d - 1/(4*w.q1) * G d := by
    rw [mem_Icc] at hd
    have k1 := H.cp hN hr hR S.x S.y S.xy hd.1 hd.2 (H.hg d)
    have k2 := H.cp hN hr hR S.x S.y S.xy hd.1 hd.2 (H.hh d)
    have k3 := H.cp hN hr hR S.x S.y S.xy hd.1 hd.2 (hu d)
    have k4 : E (fun π => q π * L Y (u1 d) π) = J (zp d) (u1 d) R R := by
      rw [← H.cp hN hr hR S.y S.x S.xy.symm hd.1 hd.2 (hu d)]
      exact E_congr fun π => by simp only [q]; ring
    have k5 : E (fun π => q π * T A0 (zh d) π) = del r d * E (fun π => q π * L X (zh d) π) := by
      have := to_L hN hr S.x (q := q) ((inv_row g (.inl Subset.rfl)).mul (inv_row g (.inr S.xy)))
        (mem_insert_self u A0) (H.hh d)
      rwa [erase_insert S.u0] at this
    have k6 : E (fun π => q π * L (insert u A2) (zg d) π) = E (fun π => q π * T A2 (zg d) π) :=
      to_T hN hr S.x S.y S.xy eC (mem_insert_self u A0) _
    simp only [B]
    rw [k5, k6, show E (fun π => q π * L X (zg d) π) = _ from k1,
      show E (fun π => q π * L X (zh d) π) = _ from k2, show E (fun π => q π * L X (u1 d) π) = _ from k3, k4]
    simp only [T_add, T_smul]
    rw [E_two, J_comm (c := zg d) (c' := zp d), J_comm (c := zh d) (c' := zp d),
      J_comm (c := u1 d) (c' := zp d)]
    ring
  refine (sum_congr rfl e).trans_le ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linear_combination b - w.a1 * t1 - w.a2 * t2 - w.a3 * t3 - w.a4 * t4
#print axioms part_gg
end Erdos1020.Tri
