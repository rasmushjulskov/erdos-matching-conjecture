import Erdos1020General.TriExchange

/-! The two exchange inequalities used in the certificate. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] [LT α] {r d e : ℕ}

/-- The only combinatorial facts about the two families that are used. -/
structure Fam (r : ℕ) (g h : Finset α → ℝ) : Prop where
  g01 : ∀ X, g X = 0 ∨ g X = 1
  h01 : ∀ X, h X = 0 ∨ h X = 1
  up : ∀ A : Finset α, A.card + 1 = r → h A = 1 → ∀ x ∉ A, g (insert x A) = 1
  no : ∀ X Y A : Finset α, X.card = r → Y.card = r → A.card + 1 = r → Disjoint X Y → Disjoint X A →
    Disjoint Y A → ¬ (g X = 1 ∧ g Y = 1 ∧ h A = 1)
  gs : Sh r g
  hs : Sh (r-1) h
  tri : ∀ x y : α, x ≠ y → x < y ∨ y < x

theorem inv_not_mem {S X : Finset α} (f : Finset α → ℝ) {i j : α} (hi : i ∉ X) (hj : j ∉ X)
    (π : Equiv.Perm α) : f (pl X (π * Equiv.swap i j)) = f (pl X π) := by
  rw [pl_mul, pl_swap (A := X) (by simp [hi, hj])]

theorem Harm.inc_one {c : Finset α → ℝ} (h : Harm 1 c) (S : Finset α) : inc c S = ∑ i ∈ S, c {i} := by
  unfold inc
  symm
  refine sum_of_injOn (fun i => {i}) (fun _ _ _ _ e => singleton_injective e) ?_ ?_ fun _ _ => rfl
  · intro i hi; simpa using hi
  · intro J hJ no
    refine h.support J fun c1 => no ?_
    obtain ⟨i, rfl⟩ := card_eq_one.mp c1
    exact ⟨i, by simpa using hJ, rfl⟩

omit [Fintype α] [DecidableEq α] [LT α] in
theorem scale_a {s a b : ℝ} (p : 2*s-1 ≠ 0) (o : (3*s-1-s) * b = -a) : s * b = -(s/(2*s-1)) * a := by
  have u := mul_inv_cancel₀ p
  rw [div_eq_mul_inv]
  linear_combination s * (2*s-1)⁻¹ * o - s * b * u
omit [Fintype α] [DecidableEq α] [LT α] in
theorem scale_b {s a : ℝ} (p : 2*s-1 ≠ 0) : (3*s-1)/(2*s-1) * a = a + s/(2*s-1) * a := by
  have u := mul_inv_cancel₀ p
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination a * u

variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R : Finset α} (hR : R.card = r)
  {g h : Finset α → ℝ} (F : Fam r g h)
include hN hr F

/-- The two other rows cannot both succeed. -/
theorem Fam.rest {A B B' : Finset α} (hA : A.card + 1 = r) (hB : B.card = r) (hB' : B'.card + 1 = r)
    (a1 : Disjoint A B) (a2 : Disjoint A B') (bb : Disjoint B B') {j : α} (jA : j ∉ A) (jB : j ∉ B)
    (jB' : j ∉ B') (yes : h A = 1) : 0 ≤ 1 - g B - h B' := by
  rcases F.g01 B with e1 | e1 <;> rcases F.h01 B' with e2 | e2 <;> rw [e1, e2] <;> try norm_num
  exact absurd ⟨e1, F.up B' hB' e2 j jB', yes⟩ (F.no B (insert j B') A hB
    (by rw [card_insert_of_notMem jB', hB']) hA (disjoint_insert_right.mpr ⟨jB, bb⟩) a1.symm
    (disjoint_insert_left.mpr ⟨jA, a2.symm⟩))

theorem Fam.rest_up {X B B' : Finset α} (hX : X.card = r) (hB : B.card + 1 = r) (hB' : B'.card + 1 = r)
    (a1 : Disjoint X B) (a2 : Disjoint X B') (bb : Disjoint B B') {j : α} (jX : j ∉ X) (jB : j ∉ B)
    (jB' : j ∉ B') (yes : g X = 1) : 0 ≤ 1 - h B - h B' := by
  rcases F.h01 B with e1 | e1 <;> rcases F.h01 B' with e2 | e2 <;> rw [e1, e2] <;> try norm_num
  exact absurd ⟨yes, F.up B' hB' e2 j jB', e1⟩ (F.no X (insert j B') B hX
    (by rw [card_insert_of_notMem jB', hB']) hB (disjoint_insert_right.mpr ⟨jX, a2⟩) a1
    (disjoint_insert_left.mpr ⟨jB, bb.symm⟩))

omit hN hr F in
/-- Pointwise sign once both exchange factors have the same direction. -/
theorem sign_mul {f f' u K : ℝ} (hf : f = 0 ∨ f = 1) (hf' : f' = 0 ∨ f' = 1) (s : 0 ≤ (f - f') * u)
    (a : f = 1 → 0 ≤ K) (b : f' = 1 → 0 ≤ K) : 0 ≤ (f - f') * u * K := by
  rcases hf with h1 | h1 <;> rcases hf' with h2 | h2
  · rw [h1, h2]; simp
  · exact mul_nonneg s (b h2)
  · exact mul_nonneg s (a h1)
  · rw [h1, h2]; simp

include hR in
theorem lower_exchange {zg zh : ℕ → Finset α → ℝ} (hg : ∀ d, Harm d (zg d)) (hh : ∀ d, Harm d (zh d))
    {m : ℝ} (eg : ∀ X : Finset α, X.card = r → ∀ π, g (pl X π) = m + ∑ d ∈ Icc 1 r, L X (zg d) π)
    {A B B' : Finset α} (hA : A.card + 1 = r) (hB : B.card = r) (hB' : B'.card + 1 = r)
    (a1 : Disjoint A B) (a2 : Disjoint A B') (bb : Disjoint B B') {j : α} (jA : j ∉ A) (jB : j ∉ B)
    (jB' : j ∉ B') (eh : Exp r (fun _ => T A) zh fun π => h (pl A π)) :
    ∑ d ∈ Icc 1 r, (E (fun π => h (pl A π) * g (pl B π) * T A (zg d) π) -
        del r d * E (fun π => h (pl A π) * g (pl B π) * M r A (insert j B') d (zg d) π)) +
      ∑ d ∈ Icc 1 r, (E (fun π => h (pl A π) * h (pl B' π) * T A (zg d) π) -
        del r d * E (fun π => h (pl A π) * h (pl B' π) * M r A (insert j B) d (zg d) π)) ≤
      ∑ d ∈ Icc 1 r, del r d * J (zg d) (zh d) R R := by
  have key := lower_core hN hr h hg (fun π => 1 - g (pl B π) - h (pl B' π)) hA jA (by
      intro i hi π
      rw [pl_mul, pl_mul, pl_swap (A := B) (by simp [jB, disjoint_left.mp a1 hi]),
        pl_swap (A := B') (by simp [jB', disjoint_left.mp a2 hi])]) (by
      intro i hi π
      have ne : i ≠ j := by rintro rfl; exact jA hi
      have ia : i ∉ insert j (A.erase i) := by simp [ne]
      refine sign_mul (F.h01 _) (F.h01 _) ?_ ?_ ?_
      · have := F.hs.pair F.tri (sol_shifted hN hr hg eg F.gs) (A := pl A π) (by rw [card_pl]; omega)
          (i := π i) (j := π j) (by simpa using hi) (by simpa using jA)
        simpa only [pl_insert, pl_erase] using this
      · intro yes
        exact F.rest hN hr (A := pl A π) (by simpa using hA) (by simpa using hB) (by simpa using hB')
          ((pl_disjoint π).mpr a1) ((pl_disjoint π).mpr a2) ((pl_disjoint π).mpr bb) (j := π j)
          (by simpa using jA) (by simpa using jB) (by simpa using jB') yes
      · intro yes
        refine F.rest hN hr (A := pl (insert j (A.erase i)) π) ?_ (by simpa using hB) (by simpa using hB')
          ((pl_disjoint π).mpr ?_) ((pl_disjoint π).mpr ?_) ((pl_disjoint π).mpr bb) (j := π i)
          (by simpa using ia) (by simpa using disjoint_left.mp a1 hi)
          (by simpa using disjoint_left.mp a2 hi) yes
        · rw [card_pl, card_insert_of_notMem (by simp [jA]), card_erase_add_one hi, hA]
        · exact disjoint_insert_left.mpr ⟨jB, a1.mono_left (erase_subset _ _)⟩
        · exact disjoint_insert_left.mpr ⟨jB', a2.mono_left (erase_subset _ _)⟩)
  rw [← sum_add_distrib]
  rw [← sub_nonneg, ← sum_sub_distrib]
  refine key.trans_eq (sum_congr rfl fun d hd => ?_)
  rw [mem_Icc] at hd
  have b := (bet_pos hd.1 hd.2).ne'
  have ne : Aᶜ.Nonempty := ⟨j, mem_compl.mpr jA⟩
  have sp (Y : Equiv.Perm α → ℝ) :
      E (fun π => h (pl A π) * (1 - g (pl B π) - h (pl B' π)) * Y π) = E (fun π => h (pl A π) * Y π) -
        E (fun π => h (pl A π) * g (pl B π) * Y π) - E (fun π => h (pl A π) * h (pl B' π) * Y π) := by
    rw [← E_sub, ← E_sub]; exact E_congr fun π => by ring
  have hm (q : Equiv.Perm α → ℝ) (Z : Finset α) (jZ : j ∈ Z) (dZ : Disjoint A Z) (iq : Inv Z q) :
      E (fun π => q π * M r A Z d (zg d) π) =
        (E (fun π => q π * L (insert j A) (zg d) π) - E (fun π => q π * T A (zg d) π)) / bet r d := by
    rw [to_P iq dZ jZ, ← E_sub, div_eq_inv_mul, ← E_mul]
    exact E_congr fun π => by unfold M; ring
  have t1 : E (fun π => h (pl A π) * T A (zg d) π) = del r d * J (zh d) (zg d) R R :=
    eh.coef hN hr hR hh (gTT hN hr hR hA) (mT hN hr hR hA) hd.1 hd.2 (hg d)
  have t2 : E (fun π => h (pl A π) * L (insert j A) (zg d) π) = del r d * J (zh d) (zg d) R R := by
    rw [← t1, to_P (Z := Aᶜ) (inv_row h (.inr disjoint_compl_left)) disjoint_compl_right
      (mem_compl.mpr jA)]
    rfl
  rw [sp, sp, hm (fun π => h (pl A π) * g (pl B π)) (insert j B') (mem_insert_self _ _)
      (disjoint_insert_right.mpr ⟨jA, a2⟩)
      ((inv_row h (.inr (disjoint_insert_left.mpr ⟨jA, a2.symm⟩))).mul
        (inv_row g (.inr (disjoint_insert_left.mpr ⟨jB, bb.symm⟩)))),
    hm (fun π => h (pl A π) * h (pl B' π)) (insert j B) (mem_insert_self _ _)
      (disjoint_insert_right.mpr ⟨jA, a1⟩)
      ((inv_row h (.inr (disjoint_insert_left.mpr ⟨jA, a1.symm⟩))).mul
        (inv_row h (.inr (disjoint_insert_left.mpr ⟨jB', bb⟩)))), t1, t2, J_comm (c := zh d) (c' := zg d)]
  have x : del r d = 1 - bet r d := by unfold bet; ring
  rw [x]; field_simp; ring

theorem upper_exchange {c : Finset α → ℝ} (hc : Harm 1 c) (sc : ∀ x y : α, x < y → c {y} ≤ c {x})
    {X B B' : Finset α} (hX : X.card = r) (hB : B.card + 1 = r) (hB' : B'.card + 1 = r)
    (a1 : Disjoint X B) (a2 : Disjoint X B') (bb : Disjoint B B') {j : α} (jX : j ∉ X) (jB : j ∉ B)
    (jB' : j ∉ B') :
    2 * (E (fun π => g (pl X π) * h (pl B π) * L X c π) -
        E (fun π => g (pl X π) * h (pl B π) * L (insert j B') c π)) ≤
      (3*r-1)/(2*r-1) * E (fun π => g (pl X π) * L X c π) := by
  have p : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have p2 : (0:ℝ) < 2*r-1 := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have p3 := p2.ne'
  set K : Equiv.Perm α → ℝ := fun π => 1 - h (pl B π) - h (pl B' π) with hK
  have sh : Sh r (inc c) := by
    intro x y lt A _ hy hx
    have e := add_sum_erase A (fun i => c {i}) hy
    rw [hc.inc_one, hc.inc_one, sum_insert (by simp [hx]), ← e]
    exact add_le_add (sc x y lt) le_rfl
  have pt (i) (hi : i ∈ X) : 0 ≤ E (fun π => g (pl X π) * K π *
      (inc c (pl X π) - inc c (pl (insert j (X.erase i)) π))) := by
    refine swap_ineq g _ K hi jX (fun π => ?_) fun π => ?_
    · simp only [hK]
      rw [pl_mul, pl_mul, pl_swap (A := B) (by simp [jB, disjoint_left.mp a1 hi]),
        pl_swap (A := B') (by simp [jB', disjoint_left.mp a2 hi])]
    have ne : i ≠ j := by rintro rfl; exact jX hi
    have ia : i ∉ insert j (X.erase i) := by simp [ne]
    refine sign_mul (F.g01 _) (F.g01 _) ?_ ?_ ?_
    · have := F.gs.pair F.tri sh (A := pl X π) (by rw [card_pl, hX])
        (i := π i) (j := π j) (by simpa using hi) (by simpa using jX)
      simpa only [pl_insert, pl_erase] using this
    · intro yes
      exact F.rest_up hN hr (X := pl X π) (by simpa using hX) (by simpa using hB) (by simpa using hB')
        ((pl_disjoint π).mpr a1) ((pl_disjoint π).mpr a2) ((pl_disjoint π).mpr bb) (j := π j)
        (by simpa using jX) (by simpa using jB) (by simpa using jB') yes
    · intro yes
      refine F.rest_up hN hr (X := pl (insert j (X.erase i)) π) ?_ (by simpa using hB) (by simpa using hB')
        ((pl_disjoint π).mpr ?_) ((pl_disjoint π).mpr ?_) ((pl_disjoint π).mpr bb) (j := π i)
        (by simpa using ia) (by simpa using disjoint_left.mp a1 hi)
        (by simpa using disjoint_left.mp a2 hi) yes
      · rw [card_pl, card_insert_of_notMem (by simp [jX]), card_erase_add_one hi, hX]
      · exact disjoint_insert_left.mpr ⟨jB, a1.mono_left (erase_subset _ _)⟩
      · exact disjoint_insert_left.mpr ⟨jB', a2.mono_left (erase_subset _ _)⟩
  have t := sum_nonneg pt
  rw [← E_sum, E_congr (Y := fun π => g (pl X π) * K π * L X c π -
      r * (g (pl X π) * K π * L {j} c π)) fun π => by
    have s := swap_sum hc (A := pl X π) (j := π j) (by simpa using jX)
    rw [sum_pl, card_pl, hX, hc.inc_one (insert (π j) (pl X π)), sum_insert (by simpa using jX),
      ← hc.inc_one] at s
    rw [← mul_sum, sum_sub_distrib, sum_const, hX, nsmul_eq_mul]
    simp only [pl_insert, pl_erase]
    rw [s, L, L, show pl {j} π = {π j} from map_singleton _ _, hc.inc_one {π j}, sum_singleton]
    push_cast; ring, E_sub, E_mul] at t
  -- a random slot of `Z` in place of `j`
  have one (q : Equiv.Perm α → ℝ) (Z : Finset α) (jZ : j ∈ Z) (iq : Inv Z q) :
      Z.card * E (fun π => q π * L {j} c π) = E (fun π => q π * L Z c π) := by
    have pZ : (Z.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨j, jZ⟩).ne'
    have := E_mean_right ⟨j, jZ⟩ q (fun k => L {k} c) (E fun π => q π * L {j} c π) fun k hk => by
      rw [moved (iq j jZ k hk) {j}, show pl {j} (Equiv.swap j k) = {k} by
        rw [show pl {j} (Equiv.swap j k) = {Equiv.swap j k j} from map_singleton _ _,
          Equiv.swap_apply_left]]
    rw [← this, ← E_mul]
    refine E_congr fun π => ?_
    have : L Z c π = ∑ k ∈ Z, L {k} c π := by
      unfold L
      rw [hc.inc_one, sum_pl]
      exact sum_congr rfl fun k _ => by
        rw [show pl {k} π = {π k} from map_singleton _ _, hc.inc_one, sum_singleton]
    rw [this]; field_simp
  have sp (Y : Equiv.Perm α → ℝ) : E (fun π => g (pl X π) * K π * Y π) = E (fun π => g (pl X π) * Y π) -
      E (fun π => g (pl X π) * h (pl B π) * Y π) - E (fun π => g (pl X π) * h (pl B' π) * Y π) := by
    rw [← E_sub, ← E_sub]; exact E_congr fun π => by simp only [hK]; ring
  have o1 := one (fun π => g (pl X π) * h (pl B π)) (insert j B') (mem_insert_self _ _)
    ((inv_row g (.inr (disjoint_insert_left.mpr ⟨jX, a2.symm⟩))).mul
      (inv_row h (.inr (disjoint_insert_left.mpr ⟨jB, bb.symm⟩))))
  have o2 := one (fun π => g (pl X π) * h (pl B' π)) (insert j B) (mem_insert_self _ _)
    ((inv_row g (.inr (disjoint_insert_left.mpr ⟨jX, a1.symm⟩))).mul
      (inv_row h (.inr (disjoint_insert_left.mpr ⟨jB', bb⟩))))
  have o3 := one (fun π => g (pl X π)) Xᶜ (mem_compl.mpr jX) (inv_row g (.inr disjoint_compl_left))
  rw [card_insert_of_notMem jB', hB'] at o1
  rw [card_insert_of_notMem jB, hB] at o2
  have o3' : E (fun π => g (pl X π) * L Xᶜ c π) = - E (fun π => g (pl X π) * L X c π) := by
    rw [neg_eq_neg_one_mul, ← E_mul]
    exact E_congr fun π => by rw [L, L, pl_compl, hc.compl]; ring
  rw [o3', card_compl, hN, hX, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at o3
  -- the two lower rows are interchangeable
  have ex : E (fun π => g (pl X π) * h (pl B' π) * L X c π) -
        E (fun π => g (pl X π) * h (pl B' π) * L (insert j B) c π) =
      E (fun π => g (pl X π) * h (pl B π) * L X c π) -
        E (fun π => g (pl X π) * h (pl B π) * L (insert j B') c π) := by
    obtain ⟨σ, s1, s2⟩ := align_pair (A := X) (B := B) (A' := X) (B' := B') rfl (by omega)
      (by rw [disjoint_iff_inter_eq_empty.mp a1, disjoint_iff_inter_eq_empty.mp a2])
    have full (B B' : Finset α) (hB : B.card + 1 = r) (hB' : B'.card + 1 = r)
        (a1 : Disjoint X B) (a2 : Disjoint X B') (bb : Disjoint B B') (jB : j ∉ B) (jB' : j ∉ B') :
        insert j B' = (X ∪ B)ᶜ := by
      refine eq_of_subset_of_card_le (subset_compl_iff_disjoint_left.mpr ?_) ?_
      · exact disjoint_insert_right.mpr ⟨by simp [jX, jB], disjoint_union_left.mpr ⟨a2, bb⟩⟩
      · rw [card_compl, card_union_of_disjoint a1, card_insert_of_notMem jB']; omega
    have s3 : pl (insert j B') σ = insert j B := by
      rw [full B B' hB hB' a1 a2 bb jB jB', full B' B hB' hB a2 a1 bb.symm jB' jB, pl_compl]
      congr 1
      unfold pl at *
      rw [map_union, s1, s2]
    rw [← E_slots σ (fun π => g (pl X π) * h (pl B π) * L X c π),
      ← E_slots σ (fun π => g (pl X π) * h (pl B π) * L (insert j B') c π)]
    simp only [L, pl_mul, s1, s2, s3]
  rw [sp, sp, mul_sub, mul_sub, o1, o2] at t
  have q : r * E (fun π => g (pl X π) * L {j} c π) =
      - (r/(2*r-1)) * E (fun π => g (pl X π) * L X c π) := by
    push_cast at o3
    exact scale_a p3 o3
  rw [q] at t
  have q' : (3*r-1)/(2*r-1) * E (fun π => g (pl X π) * L X c π) =
      E (fun π => g (pl X π) * L X c π) + r/(2*r-1) * E (fun π => g (pl X π) * L X c π) := scale_b p3
  rw [q']
  linarith
#print axioms lower_exchange
#print axioms upper_exchange
end Erdos1020.Tri
