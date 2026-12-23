import Erdos1020General.TriMoments
import Erdos1020General.TriCone

/-! Scores of three rows in a random placement, and the means as averages of
the symmetric score tests. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {n r : ℕ}

/-- Score of a row with two spare labels. -/
def st (g h : Finset (Fin n) → ℝ) (A : Finset (Fin n)) (a b : Fin n) : ℕ := by
  classical
  exact if h A = 1 then 3 else (if g (insert a A) = 1 then 1 else 0) + if g (insert b A) = 1 then 1 else 0

variable {g h : Finset (Fin n) → ℝ} (F : Fam r g h) {A A0 A1 A2 B0 B1 B2 : Finset (Fin n)}
  {a b u v u' v' : Fin n}

theorem st_comm : st g h A a b = st g h A b a := by unfold st; rw [add_comm]
theorem st_lt : st g h A a b < 4 := by unfold st; split_ifs <;> omega

section
include F
theorem st_h : h A = (bi (hb (st g h A a b)) : ℤ) := by
  unfold st
  rcases F.h01 A with e | e <;> rw [e]
  · split_ifs <;> simp_all [hb, bi]
  · simp [hb, bi]
theorem st_g (cA : A.card + 1 = r) (ab : a ≠ b) (ha : a ∉ A) (hb' : b ∉ A) :
    g (insert a A) = (bi (gb (st g h A a b) (decide (b < a))) : ℤ) := by
  have up := F.up A cA
  have key (x y : Fin n) (l : x < y) (hx : x ∉ A) (hy : y ∉ A) (e : g (insert y A) = 1) : g (insert x A) = 1 := by
    have t := F.gs x y l (insert y A) (by rw [card_insert_of_notMem hy, cA]) (mem_insert_self _ _)
      (by simp [l.ne, hx])
    rw [erase_insert hy, e] at t
    rcases F.g01 (insert x A) with z | z
    · rw [z] at t; norm_num at t
    · exact z
  unfold st
  by_cases e : h A = 1
  · rw [up e a ha]; simp [e, gb, bi]
  rcases ab.lt_or_gt with l | l
  · have k := key a b l ha hb'
    have nl : ¬ b < a := l.not_gt
    rcases F.g01 (insert a A) with p | p <;> rcases F.g01 (insert b A) with q | q <;>
      simp_all [gb, bi]
  · have k := key b a l hb' ha
    rcases F.g01 (insert a A) with p | p <;> rcases F.g01 (insert b A) with q | q <;>
      simp_all [gb, bi]
end

/-- Any two arrangements differ by a renaming of the slots. -/
theorem arrange (hN : Fintype.card (Fin n) = 3*r-1) (S : Slots r A0 A1 A2 u v) (S' : Slots r B0 B1 B2 u' v') :
    ∃ σ : Equiv.Perm (Fin n), pl A0 σ = B0 ∧ pl A1 σ = B1 ∧ pl A2 σ = B2 ∧ σ u = u' ∧ σ v = v' := by
  let lab (A0 A1 A2 : Finset (Fin n)) (u x : Fin n) : Fin 5 :=
    if x ∈ A0 then 0 else if x ∈ A1 then 1 else if x ∈ A2 then 2 else if x = u then 3 else 4
  have fib {A0 A1 A2 u v} (S : Slots r A0 A1 A2 u v) :
      (∀ x, lab A0 A1 A2 u x = 0 ↔ x ∈ A0) ∧ (∀ x, lab A0 A1 A2 u x = 1 ↔ x ∈ A1) ∧
      (∀ x, lab A0 A1 A2 u x = 2 ↔ x ∈ A2) ∧ (∀ x, lab A0 A1 A2 u x = 3 ↔ x = u) ∧
      (∀ x, lab A0 A1 A2 u x = 4 ↔ x = v) := by
    have all : insert v (insert u (A0 ∪ A1 ∪ A2)) = univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by simp [S.uv.symm, S.v0, S.v1, S.v2]),
        card_insert_of_notMem (by simp [S.u0, S.u1, S.u2]),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨S.d02, S.d12⟩), card_union_of_disjoint S.d01, hN]
      have := S.c0; have := S.c1; have := S.c2
      omega
    have mem (x) : x = v ∨ x = u ∨ (x ∈ A0 ∨ x ∈ A1) ∨ x ∈ A2 := by
      have := mem_univ x
      rw [← all] at this
      simpa [or_assoc] using this
    have d1 (x) : x ∈ A1 → x ∉ A0 := fun h k => disjoint_left.mp S.d01 k h
    have d2 (x) : x ∈ A2 → x ∉ A0 := fun h k => disjoint_left.mp S.d02 k h
    have d3 (x) : x ∈ A2 → x ∉ A1 := fun h k => disjoint_left.mp S.d12 k h
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> simp only [lab]
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all <;> intro k <;> exact d1 x k ‹_›
    · split_ifs <;> simp_all <;> intro k <;> first | exact d2 x k ‹_› | exact d3 x k ‹_›
    · constructor
      · split_ifs <;> simp_all
      · rintro rfl; simp [S.u0, S.u1, S.u2]
    · constructor
      · have := mem x; split_ifs <;> simp_all
      · rintro rfl; simp [S.v0, S.v1, S.v2, S.uv.symm]
  obtain ⟨p0, p1, p2, p3, p4⟩ := fib S
  obtain ⟨q0, q1, q2, q3, q4⟩ := fib S'
  obtain ⟨σ, hσ⟩ := align (lab A0 A1 A2 u) (lab B0 B1 B2 u') (by
    intro c
    fin_cases c
    · show (univ.filter fun x => _ = (0 : Fin 5)).card = (univ.filter fun x => _ = (0 : Fin 5)).card
      simp only [p0, q0, filter_mem_eq_inter, univ_inter]
      have := S.c0; have := S'.c0; omega
    · show (univ.filter fun x => _ = (1 : Fin 5)).card = (univ.filter fun x => _ = (1 : Fin 5)).card
      simp only [p1, q1, filter_mem_eq_inter, univ_inter]
      have := S.c1; have := S'.c1; omega
    · show (univ.filter fun x => _ = (2 : Fin 5)).card = (univ.filter fun x => _ = (2 : Fin 5)).card
      simp only [p2, q2, filter_mem_eq_inter, univ_inter]
      have := S.c2; have := S'.c2; omega
    · show (univ.filter fun x => _ = (3 : Fin 5)).card = (univ.filter fun x => _ = (3 : Fin 5)).card
      simp [p3, q3, filter_eq']
    · show (univ.filter fun x => _ = (4 : Fin 5)).card = (univ.filter fun x => _ = (4 : Fin 5)).card
      simp [p4, q4, filter_eq'])
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; rw [mem_pl, ← p0, ← q0, ← hσ, σ.apply_symm_apply]
  · ext x; rw [mem_pl, ← p1, ← q1, ← hσ, σ.apply_symm_apply]
  · ext x; rw [mem_pl, ← p2, ← q2, ← hσ, σ.apply_symm_apply]
  · rw [← q3, hσ, p3]
  · rw [← q4, hσ, p4]

/-- The score of a row in a placement. -/
def sp (g h : Finset (Fin n) → ℝ) (A : Finset (Fin n)) (u v : Fin n) (π : Equiv.Perm (Fin n)) : ℕ :=
  st g h (pl A π) (π u) (π v)
/-- Mean of one ordered test. -/
def W (g h : Finset (Fin n) → ℝ) (f : Fld) (A0 A1 A2 : Finset (Fin n)) (u v : Fin n) : ℝ := E fun π =>
  ((bi (f (sp g h A0 u v π) (sp g h A1 u v π) (sp g h A2 u v π) (decide (π v < π u)) (decide (π u < π v))) : ℤ) : ℝ)

theorem W_eq (hN : Fintype.card (Fin n) = 3*r-1) (S : Slots r A0 A1 A2 u v) (S' : Slots r B0 B1 B2 u' v')
    (f : Fld) : W g h f A0 A1 A2 u v = W g h f B0 B1 B2 u' v' := by
  obtain ⟨σ, rfl, rfl, rfl, rfl, rfl⟩ := arrange hN S S'
  unfold W
  refine (E_slots σ _).symm.trans (E_congr fun π => ?_)
  simp only [sp, pl_mul, Equiv.Perm.mul_apply]
  rfl

theorem Slots.s01 (S : Slots r A0 A1 A2 u v) : Slots r A1 A0 A2 u v :=
  ⟨S.c1, S.c0, S.c2, S.d01.symm, S.d12, S.d02, S.uv, S.u1, S.u0, S.u2, S.v1, S.v0, S.v2⟩
theorem Slots.s12 (S : Slots r A0 A1 A2 u v) : Slots r A0 A2 A1 u v :=
  ⟨S.c0, S.c2, S.c1, S.d02, S.d01, S.d12.symm, S.uv, S.u0, S.u2, S.u1, S.v0, S.v2, S.v1⟩
theorem Slots.suv (S : Slots r A0 A1 A2 u v) : Slots r A0 A1 A2 v u :=
  ⟨S.c0, S.c1, S.c2, S.d01, S.d02, S.d12, S.uv.symm, S.v0, S.v1, S.v2, S.u0, S.u1, S.u2⟩

/-- Twelve times a mean is the mean of the symmetric test. -/
theorem W_tot (hN : Fintype.card (Fin n) = 3*r-1) (S : Slots r A0 A1 A2 u v) (f : Fld) :
    12 * W g h f A0 A1 A2 u v = E fun π =>
      ((tot f (sp g h A0 u v π) (sp g h A1 u v π) (sp g h A2 u v π) : ℤ) : ℝ) := by
  have b1 := W_eq (g := g) (h := h) hN S S.s12 f
  have b2 := W_eq (g := g) (h := h) hN S S.s01 f
  have b3 := W_eq (g := g) (h := h) hN S S.s01.s12 f
  have b4 := W_eq (g := g) (h := h) hN S S.s12.s01 f
  have b5 := W_eq (g := g) (h := h) hN S S.s01.s12.s01 f
  have c0 := W_eq (g := g) (h := h) hN S S.suv f
  have c1 := W_eq (g := g) (h := h) hN S S.s12.suv f
  have c2 := W_eq (g := g) (h := h) hN S S.s01.suv f
  have c3 := W_eq (g := g) (h := h) hN S S.s01.s12.suv f
  have c4 := W_eq (g := g) (h := h) hN S S.s12.s01.suv f
  have c5 := W_eq (g := g) (h := h) hN S S.s01.s12.s01.suv f
  have : 12 * W g h f A0 A1 A2 u v = W g h f A0 A1 A2 u v + W g h f A0 A2 A1 u v + W g h f A1 A0 A2 u v +
      W g h f A1 A2 A0 u v + W g h f A2 A0 A1 u v + W g h f A2 A1 A0 u v + (W g h f A0 A1 A2 v u +
      W g h f A0 A2 A1 v u + W g h f A1 A0 A2 v u + W g h f A1 A2 A0 v u + W g h f A2 A0 A1 v u +
      W g h f A2 A1 A0 v u) := by linarith
  rw [this]
  unfold W
  simp only [← E_add]
  refine E_congr fun π => ?_
  have sw (A) : sp g h A v u π = sp g h A u v π := st_comm
  simp only [sw]
  have ne : π u ≠ π v := fun e => S.uv (π.injective e)
  rcases ne.lt_or_gt with l | l
  · have l' := l.not_gt
    simp only [l, l', decide_true, decide_false, tot, six]; push_cast; ring
  · have l' := l.not_gt
    simp only [l, l', decide_true, decide_false, tot, six]; push_cast; ring

/-- The mean of each product is the mean of its score test. -/
theorem mom_W (F : Fam r g h) (S : Slots r A0 A1 A2 u v) : mom g h A0 A1 A2 u v =
    let m := fam.map fun f => W g h f A0 A1 A2 u v
    ⟨m.g, m.h, m.gg, m.gh, m.hh, m.same, m.spare, m.a2, m.a3, m.a4, m.b2, m.b4, m.b5, m.b6, m.c2, m.c3, m.c4⟩ := by
  have bm (p q : Bool) : ((bi (p && q) : ℤ) : ℝ) = (bi p : ℤ) * (bi q : ℤ) := by cases p <;> cases q <;> simp [bi]
  have H (A : Finset (Fin n)) (π) : h (pl A π) = (bi (hb (sp g h A u v π)) : ℤ) := st_h F
  have U {A : Finset (Fin n)} (c : A.card + 1 = r) (p : u ∉ A) (q : v ∉ A) (π : Equiv.Perm (Fin n)) :
      g (pl (insert u A) π) = (bi (gb (sp g h A u v π) (decide (π v < π u))) : ℤ) := by
    rw [pl_insert]
    exact st_g F (by simpa using c) (fun e => S.uv (π.injective e)) (by simpa using p) (by simpa using q)
  have V {A : Finset (Fin n)} (c : A.card + 1 = r) (p : u ∉ A) (q : v ∉ A) (π : Equiv.Perm (Fin n)) :
      g (pl (insert v A) π) = (bi (gb (sp g h A u v π) (decide (π u < π v))) : ℤ) := by
    rw [pl_insert, st_g F (by simpa using c) (fun e => S.uv (π.injective e).symm) (by simpa using q)
      (by simpa using p), st_comm]; rfl
  simp only [mom, MomV.map, fam, W, bm, H, U S.c0 S.u0 S.v0, U S.c1 S.u1 S.v1, U S.c2 S.u2 S.v2,
    V S.c0 S.u0 S.v0, V S.c1 S.u1 S.v1, V S.c2 S.u2 S.v2]
#print axioms W_tot
#print axioms mom_W
end Erdos1020.Tri
