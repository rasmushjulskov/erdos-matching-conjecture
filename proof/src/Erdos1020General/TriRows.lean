import Erdos1020General.TriBlock

/-! The weighted inequality on the two means, and the four score types that
remain in the case of equality. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {n r : ℕ} {g h : Finset (Fin n) → ℝ} {A0 A1 A2 : Finset (Fin n)} {u v : Fin n}

theorem E_zero {X : Equiv.Perm (Fin n) → ℝ} (h : ∀ π, 0 ≤ X π) (e : E X = 0) (π) : X π = 0 := by
  have c : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have s : ∑ π, X π = 0 := (div_eq_zero_iff.mp e).resolve_right c
  exact (sum_eq_zero_iff_of_nonneg fun π _ => h π).mp s π (mem_univ _)

theorem dot_E {β : Type} (P : β → Equiv.Perm (Fin n) → ℝ) : ∀ (l : List ℤ) (t : List β),
    dot zr l (t.map fun s => E (P s)) = E fun π => dot zr l (t.map fun s => P s π)
  | [], t => by simp [dot, E_const]
  | a :: l, [] => by simp [dot, E_const]
  | a :: l, s :: t => by simp only [List.map, dot, dot_E P l t, E_add, E_mul]

theorem idot_cast : ∀ (l t : List ℤ), ((idot l t : ℤ) : ℝ) = dot zr l (t.map fun a : ℤ => (a:ℝ))
  | [], t => by simp [idot, dot]
  | a :: l, [] => by simp [idot, dot]
  | a :: l, b :: t => by simp only [idot, List.map, dot, ← idot_cast l t]; push_cast; ring

theorem law {x y z : ℕ} (hx : x < 4) (hy : y < 4) (hz : z < 4) (ok : fine x y z = true) {f : Fld}
    (hf : f ∈ fam.list) : dot zr (tab f) (types.map fun s => ((is s x y z : ℤ) : ℝ)) = (tot f x y z : ℤ) := by
  have a := states_ok
  simp only [okS, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at a
  have b := (a x hx y hy z hz).resolve_left (by simp [ok]) f hf
  rw [← eq_of_beq b, idot_cast, List.map_map]; rfl

/-- Three scores that can occur in the case of equality. -/
def last (x y z : ℕ) : Bool := six' 0 3 3 x y z || six' 0 0 3 x y z || six' 1 1 3 x y z || six' 2 2 2 x y z

theorem last_of {x y z : ℕ} (hx : x < 4) (hy : y < 4) (hz : z < 4) (ok : fine x y z = true)
    (e : ∀ s ∈ (types.drop 4), is s x y z = 0) : last x y z = true := by
  have : ∀ x < 4, ∀ y < 4, ∀ z < 4, fine x y z = true → (∀ s ∈ (types.drop 4), is s x y z = 0) →
    last x y z = true := by decide +kernel
  exact this x hx y hy z hz ok e

theorem sp_fine (F : Fam r g h) (S : Slots r A0 A1 A2 u v) (π : Equiv.Perm (Fin n)) :
    fine (sp g h A0 u v π) (sp g h A1 u v π) (sp g h A2 u v π) = true := by
  have key {A B C : Finset (Fin n)} (S : Slots r A B C u v) :
      (!(decide (1 ≤ sp g h A u v π) && decide (2 ≤ sp g h B u v π) && decide (sp g h C u v π = 3))) = true := by
    by_contra! no
    simp only [ne_eq, Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at no
    obtain ⟨⟨a, b⟩, c⟩ := no
    have ne : π u ≠ π v := fun e => S.uv (π.injective e)
    have hc : h (pl C π) = 1 := by
      rw [st_h F (a := π u) (b := π v)]
      show ((bi (hb (sp g h C u v π)) : ℤ) : ℝ) = 1
      rw [c]; simp [hb, bi]
    have ga (x y : Fin n) (S : Slots r A B C x y) (l : π x < π y)
        (a : 1 ≤ st g h (pl A π) (π x) (π y)) (b : 2 ≤ st g h (pl B π) (π x) (π y)) : False := by
      have p : g (insert (π x) (pl A π)) = 1 := by
        rw [st_g F (by simpa using S.c0) l.ne (by simpa using S.u0) (by simpa using S.v0)]
        simp [l.not_gt, gb, a, bi]
      have q : g (insert (π y) (pl B π)) = 1 := by
        rw [st_g F (by simpa using S.c1) l.ne' (by simpa using S.v1) (by simpa using S.u1), st_comm]
        simp [l, gb, b, bi]
      rw [← pl_insert] at p q
      refine F.no _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ⟨p, q, hc⟩
      · rw [card_pl, S.x]
      · rw [card_pl, S.y]
      · rw [card_pl, S.c2]
      · exact (pl_disjoint π).mpr S.xy
      · exact (pl_disjoint π).mpr S.x2
      · exact (pl_disjoint π).mpr S.y2
    rcases ne.lt_or_gt with l | l
    · exact ga u v S l a b
    · exact ga v u S.suv l (by rw [st_comm]; exact a) (by rw [st_comm]; exact b)
  have k1 := key S
  have k2 := key S.s12
  have k3 := key S.s01
  have k4 := key S.s01.s12
  have k5 := key S.s12.s01
  have k6 := key S.s01.s12.s01
  simp only [fine, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩

theorem core (hn : n = 3*r-1) (hr : 3 ≤ r) (F : Fam r g h) (S : Slots r A0 A1 A2 u v) :
    let a := E fun π => g (pl (insert u A0) π)
    let b := E fun π => h (pl A1 π)
    let x : ℝ := 1/r
    (5-2*x) * a + (4-2*x) * b ≤ 5-2*x ∧ ((5-2*x) * a + (4-2*x) * b = 5-2*x →
      ∀ π, last (sp g h A0 u v π) (sp g h A1 u v π) (sp g h A2 u v π) = true) := by
  intro a b x
  have hN : Fintype.card (Fin n) = 3*r-1 := by rw [Fintype.card_fin, hn]
  obtain ⟨x0, x1⟩ := x_le hr
  let P (s : ℕ × ℕ × ℕ) (π : Equiv.Perm (Fin n)) : ℝ :=
    ((is s (sp g h A0 u v π) (sp g h A1 u v π) (sp g h A2 u v π) : ℤ) : ℝ)
  have P0 (s) (π) : 0 ≤ P s π := by simp only [P, is, bi]; split_ifs <;> simp
  let p := types.map fun s => E (P s)
  have L {f : Fld} (hf : f ∈ fam.list) : dot zr (tab f) p = 12 * W g h f A0 A1 A2 u v := by
    rw [W_tot hN S, dot_E]
    exact E_congr fun π => law st_lt st_lt st_lt (sp_fine F S π) hf
  have M := mom_W F S
  have ea : a = W g h fam.g A0 A1 A2 u v := congrArg Mom.g M
  have eb : b = W g h fam.h A0 A1 A2 u v := congrArg Mom.h M
  have one : W g h fam.one A0 A1 A2 u v = 1 := by simp [W, fam, bi, E_const]
  have eq : (fam.map fun f => dot zr (tab f) p / 12) = fam.map fun f => W g h f A0 A1 A2 u v := by
    have L' {f : Fld} (hf : f ∈ fam.list) : dot zr (tab f) p / 12 = W g h f A0 A1 A2 u v := by
      rw [L hf]; ring
    simp only [MomV.map]
    congr 1 <;> exact L' (by simp [MomV.list])
  have c := cst_le (fun _ _ => ne_of_lt) hN hr F S
  rw [M, ← cst_hom (wX (1/r)) (fam.map fun f => W g h f A0 A1 A2 u v) one, ← eq] at c
  have B := block x0.le (by linarith) (p := p) (by
      intro c hc
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc
      exact E_nonneg (P0 s)) (by rw [L (by simp [MomV.list]), one, mul_one]) (by simp [p, types]) c
  rw [L (f := fam.g) (by simp [MomV.list]), L (f := fam.h) (by simp [MomV.list]), ← ea, ← eb] at B
  refine ⟨by have := B.1; simp only [x]; linarith, fun e π => ?_⟩
  have z := B.2 (by simp only [x] at e; linarith)
  refine last_of st_lt st_lt st_lt (sp_fine F S π) fun s hs => ?_
  have q : ∀ s ∈ types.drop 4, E (P s) = 0 := by
    have gen : ∀ (l : List (ℕ × ℕ × ℕ)), fsq (l.map fun _ => true) (l.map fun s => E (P s)) = 0 →
        ∀ s ∈ l, E (P s) = 0 := by
      have nn : ∀ (l : List (ℕ × ℕ × ℕ)), 0 ≤ fsq (l.map fun _ => true) (l.map fun s => E (P s)) := by
        intro l
        induction l with
        | nil => simp [fsq]
        | cons s l i => simp only [List.map, fsq, ite_true]; nlinarith [mul_self_nonneg (E (P s))]
      intro l
      induction l with
      | nil => simp
      | cons s l i =>
        intro z
        simp only [List.map, fsq, ite_true] at z
        have a := nn l
        have b := mul_self_nonneg (E (P s))
        intro s' hs'
        rcases List.mem_cons.mp hs' with e | e
        · rw [e]; exact mul_self_eq_zero.mp (by linarith)
        · exact i (by linarith) s' e
    refine gen _ ?_
    have : fsq (false :: flags.tail) p = fsq ((types.drop 4).map fun _ => true) ((types.drop 4).map fun s => E (P s)) := by
      simp [p, types, flags, fsq]
    rw [← this]; exact z
  have := E_zero (P0 s) (q s hs) π
  simp only [P] at this
  exact_mod_cast this
#print axioms core
end Erdos1020.Tri
