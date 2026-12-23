import Erdos1020General.TriMaster

/-! The mixed pair and the lower pair of the master inequality. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type} [Fintype α] [DecidableEq α] {r d : ℕ}
variable [LT α] (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R : Finset α} (hR : R.card = r)
  {g h : Finset α → ℝ} (F : Fam r g h) {A0 A1 A2 : Finset α} {u v : α}
  {zg zh zp zq zs zk : ℕ → Finset α → ℝ} (H : Setup r g h A0 A1 A2 u v zg zh zp zq zs zk)

theorem P_eq (B C : Finset α) (c : Finset α → ℝ) (h0 : 1 ≤ d) (hd : d ≤ r) (π : Equiv.Perm α) :
    P B C c π = T B c π + bet r d * M r B C d c π := by
  have := (bet_pos h0 hd).ne'
  unfold M; field_simp; ring

/-- Exchange part on the mixed pair. -/
def exM (g h : Finset α → ℝ) (r : ℕ) (X B Z : Finset α) (z : ℕ → Finset α → ℝ) (d : ℕ) : ℝ :=
  E (fun π => g (pl X π) * h (pl B π) * T B (z d) π) -
    del r d * E (fun π => g (pl X π) * h (pl B π) * M r B Z d (z d) π)
def exL (g h : Finset α → ℝ) (r : ℕ) (X B Z : Finset α) (z : ℕ → Finset α → ℝ) (d : ℕ) : ℝ :=
  if d = 1 then (2*r-1)/(3*r-1) * del r d * (E (fun π => g (pl X π) * h (pl B π) * L X (z d) π) -
    E (fun π => g (pl X π) * h (pl B π) * L Z (z d) π)) else 0

include hN hr hR H F

theorem part_gh {m : Mom} (e0 : m = mom g h A0 A1 A2 u v) (w : Wt ℝ) (q2 : 0 < w.q2) {u2 u3 cc mc : ℕ → Finset α → ℝ} (hu : ∀ d, Harm d (u2 d))
    (hu' : ∀ d, Harm d (u3 d))
    (ec : ∀ d, cc d = (w.b4 * del r d + -(w.J * (scR w r d).kap)) • zh d + w.b6 • zg d)
    (em : ∀ d, mc d = (bet r d * w.b5 + -(del r d * w.I)) • zg d) :
    ∑ d ∈ Icc 1 r, (w.b1 * J (zg d) (zq d) R R + (w.b2 * del r d + w.J * (scR w r d).kap) * J (zh d) (zq d) R R +
      del r d * (w.b3 * J (zh d) (zs d) R R + (w.b5 + w.I) * J (zg d) (zs d) R R) - J (u2 d) (zq d) R R -
      del r d * J (u3 d) (zs d) R R - 1/(4*w.q2) * (J (u2 d) (u2 d) R R + del r d * J (u3 d) (u3 d) R R +
        bq r d * J (mc d) (mc d) R R + J (cc d) (cc d) R R +
        2 * del r d * rho r d * J (u2 d) (u3 d) R R + 2 * rho r d * J (u2 d) (mc d) R R +
        2 * rho r d * J (u2 d) (cc d) R R + 2 * del r d * rho r d * J (u3 d) (cc d) R R -
        2 * rho r d * J (mc d) (cc d) R R)) ≤
    - ((w.b1 * (m.gh * m.g - m.gh) + w.b2 * (m.gh * m.h - m.b2) + w.b3 * (m.gh * m.h - m.gh) +
      w.b4 * (m.gh * m.h - m.b4) + w.b5 * (m.gh * m.g - m.b5) + w.b6 * (m.gh * m.g - m.b6)) +
      w.q2 * (m.gh * m.gh - m.gh)) +
    w.I * ∑ d ∈ Icc 1 r, exM g h r (insert u A0) A1 (insert v A2) zg d +
    w.J * ∑ d ∈ Icc 1 r, exL g h r (insert u A0) A1 (insert v A2) zh d := by
  have S := H.S
  subst e0
  set m := mom g h A0 A1 A2 u v
  let X := insert u A0
  let Z := insert v A2
  let q : Equiv.Perm α → ℝ := fun π => g (pl X π) * h (pl A1 π)
  have hC (d) : Harm d (cc d) := by rw [ec]; exact ((H.hh d).smul _).add ((H.hg d).smul _)
  have hM (d) : Harm d (mc d) := by rw [em]; exact (H.hg d).smul _
  let B : ℕ → ℝ := fun d => E (fun π => q π * L X (u2 d) π) + E (fun π => q π * T A1 (u3 d) π) +
    E (fun π => q π * M r A1 Z d (mc d) π) + E (fun π => q π * L Z (cc d) π)
  let G : ℕ → ℝ := fun d => J (u2 d) (u2 d) R R + del r d * J (u3 d) (u3 d) R R +
        bq r d * J (mc d) (mc d) R R + J (cc d) (cc d) R R +
        2 * del r d * rho r d * J (u2 d) (u3 d) R R + 2 * rho r d * J (u2 d) (mc d) R R +
        2 * rho r d * J (u2 d) (cc d) R R + 2 * del r d * rho r d * J (u3 d) (cc d) R R -
        2 * rho r d * J (mc d) (cc d) R R
  have b : 0 ≤ w.q2 * (m.gh - m.gh ^ 2) + ∑ d ∈ Icc 1 r, B d + 1/(4*w.q2) * ∑ d ∈ Icc 1 r, G d :=
    gh_bound hN hr hR hu hu' hM hC q (fun π => by
      simp only [q]; linear_combination (h (pl A1 π))^2 * F.gsq (pl X π) + g (pl X π) * F.hsq (pl A1 π))
    q2 (show 4 * w.q2 * (1/(4*w.q2)) = 1 by field_simp) S.x S.c1 S.z S.x1 S.xz S.oz
  have t1 : m.gh = m.gh * m.g + ∑ d ∈ Icc 1 r, E (fun π => q π * L X (zg d) π) := by
    refine Eq.trans ?_ ((H.eg X S.x).test q)
    exact E_congr fun π => by simp only [q]; linear_combination - h (pl A1 π) * F.gsq (pl X π)
  have t2 : m.b2 = m.gh * m.h + ∑ d ∈ Icc 1 r, E (fun π => q π * T A0 (zh d) π) := by
    rw [show m.h = E fun π => h (pl A0 π) from E_card h (by have := S.c0; have := S.c1; omega)]
    exact (H.eh A0 S.c0).test q
  have t3 : m.gh = m.gh * m.h + ∑ d ∈ Icc 1 r, E (fun π => q π * T A1 (zh d) π) := by
    refine Eq.trans ?_ ((H.eh A1 S.c1).test q)
    exact E_congr fun π => by simp only [q]; linear_combination - g (pl X π) * F.hsq (pl A1 π)
  have t4 : m.b4 = m.gh * m.h + ∑ d ∈ Icc 1 r, E (fun π => q π * T A2 (zh d) π) := by
    rw [show m.h = E fun π => h (pl A2 π) from E_card h (by have := S.c2; have := S.c1; omega)]
    exact (H.eh A2 S.c2).test q
  have t5 : m.b5 = m.gh * m.g + ∑ d ∈ Icc 1 r, E (fun π => q π * L (insert v A1) (zg d) π) := by
    rw [show m.g = E fun π => g (pl (insert v A1) π) from E_card g (by rw [S.x, S.y])]
    exact (H.eg _ S.y).test q
  have t6 : m.b6 = m.gh * m.g + ∑ d ∈ Icc 1 r, E (fun π => q π * L Z (zg d) π) := by
    rw [show m.g = E fun π => g (pl Z π) from E_card g (by rw [S.x, S.z])]
    exact (H.eg _ S.z).test q
  have iX : Inv X q := (inv_row g (.inl Subset.rfl)).mul (inv_row h (.inr S.x1))
  have iZ : Inv Z q := (inv_row g (.inr S.xz.symm)).mul (inv_row h (.inr S.oz.symm))
  have e (d) (hd : d ∈ Icc 1 r) : w.b1 * J (zg d) (zq d) R R +
      (w.b2 * del r d + w.J * (scR w r d).kap) * J (zh d) (zq d) R R +
      del r d * (w.b3 * J (zh d) (zs d) R R + (w.b5 + w.I) * J (zg d) (zs d) R R) - J (u2 d) (zq d) R R -
      del r d * J (u3 d) (zs d) R R - 1/(4*w.q2) * G d =
      w.b1 * E (fun π => q π * L X (zg d) π) + w.b2 * E (fun π => q π * T A0 (zh d) π) +
      w.b3 * E (fun π => q π * T A1 (zh d) π) + w.b4 * E (fun π => q π * T A2 (zh d) π) +
      w.b5 * E (fun π => q π * L (insert v A1) (zg d) π) + w.b6 * E (fun π => q π * L Z (zg d) π) +
      w.I * exM g h r X A1 Z zg d + w.J * exL g h r X A1 Z zh d - B d - 1/(4*w.q2) * G d := by
    rw [mem_Icc] at hd
    have k1 {a} (ha : Harm d a) : E (fun π => q π * L X a π) = J a (zq d) R R := by
      rw [J_comm]; exact H.cq hN hr hR S.x S.c1 S.x1 hd.1 hd.2 ha
    have k2 {a} (ha : Harm d a) : E (fun π => q π * T A1 a π) = del r d * J a (zs d) R R := by
      rw [J_comm]; exact H.cs hN hr hR S.x S.c1 S.x1 hd.1 hd.2 ha
    have k5 : E (fun π => q π * T A0 (zh d) π) = del r d * E (fun π => q π * L X (zh d) π) := by
      have := to_L hN hr S.x iX (mem_insert_self u A0) (H.hh d)
      rwa [erase_insert S.u0] at this
    have k6 : E (fun π => q π * T A2 (zh d) π) = del r d * E (fun π => q π * L Z (zh d) π) := by
      have := to_L hN hr S.z iZ (mem_insert_self v A2) (H.hh d)
      rwa [erase_insert S.v2] at this
    have k7 : E (fun π => q π * L (insert v A1) (zg d) π) =
        E (fun π => q π * T A1 (zg d) π) + bet r d * E (fun π => q π * M r A1 Z d (zg d) π) := by
      rw [to_P iZ S.oz (mem_insert_self v A2), ← E_mul, ← E_add]
      exact E_congr fun π => by rw [P_eq A1 Z _ hd.1 hd.2]; ring
    have k8 : exL g h r X A1 Z zh d = (scR w r d).kap *
        (E (fun π => q π * L X (zh d) π) - E (fun π => q π * L Z (zh d) π)) := by
      unfold exL scR; simp only [q]; split_ifs <;> ring
    have k9 : exM g h r X A1 Z zg d = E (fun π => q π * T A1 (zg d) π) -
      del r d * E (fun π => q π * M r A1 Z d (zg d) π) := rfl
    simp only [B]
    rw [k8, k9, k5, k6, k7, k1 (hu d), k2 (hu' d), ec, em]
    simp only [L_add, L_smul, M_smul]
    rw [E_two, E_one, k1 (H.hg d), k1 (H.hh d), k2 (H.hg d), k2 (H.hh d)]
    ring
  refine (sum_congr rfl e).trans_le ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linear_combination b - w.b1 * t1 - w.b2 * t2 - w.b3 * t3 - w.b4 * t4 - w.b5 * t5 - w.b6 * t6

/-- Exchange part on the lower pair. -/
theorem part_hh {m : Mom} (e0 : m = mom g h A0 A1 A2 u v) (w : Wt ℝ) (q3 : 0 < w.q3) {u4 cc mc : ℕ → Finset α → ℝ} (hu : ∀ d, Harm d (u4 d))
    (ec : ∀ d, cc d = (w.c2 * del r d) • zh d + w.c4 • zg d)
    (em : ∀ d, mc d = (1/2 * (bet r d * w.c3 + -(del r d * w.I))) • zg d) :
    ∑ d ∈ Icc 1 r, (del r d * (w.c1 * J (zh d) (zk d) R R + (w.c3 + w.I) * J (zg d) (zk d) R R) -
      2 * del r d * J (u4 d) (zk d) R R -
      1/(4*w.q3) * (2 * (del r d + del r d ^ 2 * rho r d) * J (u4 d) (u4 d) R R +
        4 * del r d * rho r d * J (u4 d) (mc d) R R + 4 * del r d * rho r d * J (u4 d) (cc d) R R +
        2 * (bs r d + rho r d * mm r d) * J (mc d) (mc d) R R -
        4 * rho r d * mu r * J (mc d) (cc d) R R + xi r d * J (cc d) (cc d) R R)) ≤
    - ((w.c1 * (m.hh * m.h - m.hh) + w.c2 * (m.hh * m.h - m.c2) + w.c3 * (m.hh * m.g - m.c3) +
      w.c4 * (m.hh * m.g - m.c4)) + w.q3 * (m.hh * m.hh - m.hh)) +
    w.I * ∑ d ∈ Icc 1 r, exM h h r A2 A1 (insert v (insert u A0)) zg d := by
  have S := H.S
  subst e0
  set m := mom g h A0 A1 A2 u v
  let W := insert v (insert u A0)
  let q : Equiv.Perm α → ℝ := fun π => h (pl A1 π) * h (pl A2 π)
  have hC (d) : Harm d (cc d) := by rw [ec]; exact ((H.hh d).smul _).add ((H.hg d).smul _)
  have hM (d) : Harm d (mc d) := by rw [em]; exact (H.hg d).smul _
  let B : ℕ → ℝ := fun d => E (fun π => q π * T A1 (u4 d) π) + E (fun π => q π * T A2 (u4 d) π) +
    E (fun π => q π * M r A1 W d (mc d) π) + E (fun π => q π * M r A2 W d (mc d) π) +
    E (fun π => q π * U W (cc d) π)
  let G : ℕ → ℝ := fun d => 2 * (del r d + del r d ^ 2 * rho r d) * J (u4 d) (u4 d) R R +
        4 * del r d * rho r d * J (u4 d) (mc d) R R + 4 * del r d * rho r d * J (u4 d) (cc d) R R +
        2 * (bs r d + rho r d * mm r d) * J (mc d) (mc d) R R -
        4 * rho r d * mu r * J (mc d) (cc d) R R + xi r d * J (cc d) (cc d) R R
  have b : 0 ≤ w.q3 * (m.hh - m.hh ^ 2) + ∑ d ∈ Icc 1 r, B d + 1/(4*w.q3) * ∑ d ∈ Icc 1 r, G d :=
    hh_bound hN hr hR hu hM hC q (fun π => by
      simp only [q]; linear_combination (h (pl A2 π))^2 * F.hsq (pl A1 π) + h (pl A1 π) * F.hsq (pl A2 π))
    q3 (show 4 * w.q3 * (1/(4*w.q3)) = 1 by field_simp) S.c1 S.c2 S.w S.d12 S.w1 S.w2
  have t1 : m.hh = m.hh * m.h + ∑ d ∈ Icc 1 r, E (fun π => q π * T A1 (zh d) π) := by
    refine Eq.trans ?_ ((H.eh A1 S.c1).test q)
    exact E_congr fun π => by simp only [q]; linear_combination - h (pl A2 π) * F.hsq (pl A1 π)
  have t2 : m.c2 = m.hh * m.h + ∑ d ∈ Icc 1 r, E (fun π => q π * T A0 (zh d) π) := by
    rw [show m.h = E fun π => h (pl A0 π) from E_card h (by have := S.c0; have := S.c1; omega)]
    exact (H.eh A0 S.c0).test q
  have t3 : m.c3 = m.hh * m.g + ∑ d ∈ Icc 1 r, E (fun π => q π * L (insert v A1) (zg d) π) := by
    rw [show m.g = E fun π => g (pl (insert v A1) π) from E_card g (by rw [S.x, S.y])]
    exact (H.eg _ S.y).test q
  have t4 : m.c4 = m.hh * m.g + ∑ d ∈ Icc 1 r, E (fun π => q π * L (insert u A0) (zg d) π) :=
    (H.eg _ S.x).test q
  have iW : Inv W q := (inv_row h (.inr S.w1.symm)).mul (inv_row h (.inr S.w2.symm))
  obtain ⟨σ, s1, s2⟩ := align_pair (A := A1) (B := A2) (A' := A2) (B' := A1)
    (by have := S.c1; have := S.c2; omega) (by have := S.c1; have := S.c2; omega) (by rw [inter_comm])
  have eW : W = (A1 ∪ A2)ᶜ := by
    refine eq_of_subset_of_card_le (subset_compl_iff_disjoint_left.mpr
      (disjoint_union_left.mpr ⟨S.w1, S.w2⟩)) ?_
    have := S.c1; have := S.c2
    rw [card_compl, card_union_of_disjoint S.d12, S.w]; omega
  have s3 : pl W σ = W := by
    rw [eW, pl_compl]; congr 1
    unfold pl at *
    rw [map_union, s1, s2, union_comm]
  have e (d) (hd : d ∈ Icc 1 r) :
      del r d * (w.c1 * J (zh d) (zk d) R R + (w.c3 + w.I) * J (zg d) (zk d) R R) -
      2 * del r d * J (u4 d) (zk d) R R - 1/(4*w.q3) * G d =
      w.c1 * E (fun π => q π * T A1 (zh d) π) + w.c2 * E (fun π => q π * T A0 (zh d) π) +
      w.c3 * E (fun π => q π * L (insert v A1) (zg d) π) +
      w.c4 * E (fun π => q π * L (insert u A0) (zg d) π) +
      w.I * exM h h r A2 A1 W zg d - B d - 1/(4*w.q3) * G d := by
    rw [mem_Icc] at hd
    have k1 {a} (ha : Harm d a) : E (fun π => q π * T A1 a π) = del r d * J a (zk d) R R := by
      rw [J_comm]; exact H.ck hN hr hR S.c1 S.c2 S.d12 hd.1 hd.2 ha
    have k2 {a} (ha : Harm d a) : E (fun π => q π * T A2 a π) = del r d * J a (zk d) R R := by
      rw [J_comm, ← H.ck hN hr hR S.c2 S.c1 S.d12.symm hd.1 hd.2 ha]
      exact E_congr fun π => by simp only [q]; ring
    have k3 : E (fun π => q π * M r A2 W d (zg d) π) = E (fun π => q π * M r A1 W d (zg d) π) := by
      rw [← E_slots σ (fun π => q π * M r A1 W d (zg d) π)]
      refine E_congr fun π => ?_
      rw [M_slots, s1, s3]
      simp only [q, pl_mul, s1, s2]; ring
    have k5 : E (fun π => q π * T A0 (zh d) π) = del r d * E (fun π => q π * U W (zh d) π) := by
      have := to_W hN hr S.w iW (mem_insert_self v (insert u A0))
        (mem_insert_of_mem (mem_insert_self u A0)) S.uv.symm (H.hh d)
      rwa [erase_insert S.vx, erase_insert S.u0] at this
    have k6 : E (fun π => q π * L (insert u A0) (zg d) π) = E (fun π => q π * U W (zg d) π) := by
      have := to_U iW (mem_insert_self v (insert u A0)) (zg d)
      rwa [erase_insert S.vx] at this
    have k7 : E (fun π => q π * L (insert v A1) (zg d) π) =
        E (fun π => q π * T A1 (zg d) π) + bet r d * E (fun π => q π * M r A1 W d (zg d) π) := by
      rw [to_P iW S.w1 (mem_insert_self v _), ← E_mul, ← E_add]
      exact E_congr fun π => by rw [P_eq A1 W _ hd.1 hd.2]; ring
    have k9 : exM h h r A2 A1 W zg d = E (fun π => q π * T A1 (zg d) π) -
        del r d * E (fun π => q π * M r A1 W d (zg d) π) := by
      unfold exM; congr 1
      · exact E_congr fun π => by simp only [q]; ring
      · congr 1; exact E_congr fun π => by simp only [q]; ring
    simp only [B]
    rw [k9, k5, k6, k7, k1 (hu d), k2 (hu d), ec, em]
    simp only [U_add, U_smul, M_smul]
    rw [E_two, E_one, E_one, k3, k1 (H.hg d), k1 (H.hh d)]
    ring
  refine (sum_congr rfl e).trans_le ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linear_combination b - w.c1 * t1 - w.c2 * t2 - w.c3 * t3 - w.c4 * t4
#print axioms part_gh
#print axioms part_hh
end Erdos1020.Tri
