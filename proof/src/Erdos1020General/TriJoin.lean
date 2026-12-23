import Erdos1020General.TriRows
import Erdos1020General.ChordConclusion

/-! The three-row inequality for families, with the four score patterns at
equality. Together they exclude every chord with matching number two. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
open Twin ThreePatterns
variable {n r d : ℕ} {G H : Family n}

def ig (G : Family n) (X : Finset (Fin n)) : ℝ := by classical exact if X ∈ G then 1 else 0
theorem ig_one {X} : ig G X = 1 ↔ X ∈ G := by unfold ig; split_ifs <;> simp_all

theorem E_ig (u : ∀ X ∈ G, X.card = r) (A : Finset (Fin n)) (hA : A.card = r) :
    (n.choose r : ℝ) * E (fun π => ig G (pl A π)) = G.card := by
  have e : E (fun π => ∑ B ∈ univ.powersetCard r, ig G (pl B π)) = G.card := by
    rw [E_congr (Y := fun _ => (G.card : ℝ)), E_const]
    intro π
    have : ∑ B ∈ univ.powersetCard r, ig G (pl B π) = ∑ X ∈ univ.powersetCard r, ig G X := by
      refine sum_bij (fun B _ => pl B π) (fun B h => ?_) (fun B _ C _ e => ?_) (fun X h => ?_) fun _ _ => rfl
      · simpa using h
      · exact map_injective _ e
      · refine ⟨pl X π⁻¹, by simpa using h, ?_⟩
        rw [← pl_mul, mul_inv_cancel]
        ext x; rw [mem_pl]; rfl
    rw [this]
    simp only [ig]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    exact inter_eq_right.mpr fun X h => by simp [u X h]
  rw [E_sum, sum_congr rfl (g := fun _ => E fun π => ig G (pl A π))] at e
  · rw [← e, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro B hB
    exact E_card _ (by rw [hA]; simpa using hB)

theorem sh_ig (sh : IsLeftShifted G) (a : ℕ) : Sh a (ig G) := by
  intro x y l A _ hy hx
  by_cases m : A ∈ G
  · rw [ig_one.mpr m, ig_one.mpr (sh x y l A m hy hx)]
  · unfold ig; split_ifs <;> simp

theorem elig {A : Finset (Fin n)} (h : A ∈ eligible 3 r G) : A.card = r-1 ∧
    (∀ x : Fin n, x ∉ A → insert x A ∈ G) ∧ ¬ (G.filter fun b => Disjoint b A).HasHypergraphMatching 2 := by
  classical
  unfold eligible at h
  have a := mem_filter.mp h
  exact ⟨in_layer.mp a.1, a.2⟩

theorem fam_of (hr : 1 ≤ r) (sg : IsLeftShifted G) (sh : IsLeftShifted H) (sub : H ⊆ eligible 3 r G) :
    Fam r (ig G) (ig H) where
  g01 X := by unfold ig; split_ifs <;> simp
  h01 X := by unfold ig; split_ifs <;> simp
  up A _ h x hx := ig_one.mpr ((elig (sub (ig_one.mp h))).2.1 x hx)
  no X Y A cx _ _ xy xa ya := by
    rintro ⟨p, q, s⟩
    rw [ig_one] at p q s
    refine (elig (sub s)).2.2 ⟨{X, Y}, ?_, ?_, ?_⟩
    · intro Z hZ
      rcases mem_insert.mp hZ with e | e
      · rw [e]; exact mem_filter.mpr ⟨p, xa⟩
      · rw [mem_singleton.mp e]; exact mem_filter.mpr ⟨q, ya⟩
    · refine card_pair fun e => ?_
      rw [← e, disjoint_self_iff_empty] at xy
      rw [xy, card_empty] at cx; omega
    · intro Z hZ W hW ne
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ hW
      rcases hZ with rfl | rfl <;> rcases hW with rfl | rfl
      · exact (ne rfl).elim
      · exact xy
      · exact xy.symm
      · exact (ne rfl).elim
  gs := sh_ig sg r
  hs := sh_ig sh (r-1)
  tri _ _ h := h.lt_or_gt

theorem slots_exist (hn : n = 3*(d+1)-1) : ∃ (A B C : Finset (Fin n)) (u v : Fin n), Slots (d+1) A B C u v := by
  have take (S : Finset (Fin n)) (k : ℕ) (h : S.card + k ≤ n) : ∃ T : Finset (Fin n), T.card = k ∧ Disjoint S T := by
    obtain ⟨T, t, c⟩ := exists_subset_card_eq (show k ≤ Sᶜ.card by rw [card_compl, Fintype.card_fin]; omega)
    exact ⟨T, c, (subset_compl_iff_disjoint_left.mp t)⟩
  obtain ⟨A, ca, _⟩ := take ∅ d (by simp; omega)
  obtain ⟨B, cb, ab⟩ := take A d (by omega)
  obtain ⟨C, cc, abc⟩ := take (A ∪ B) d (by have := card_union_le A B; omega)
  obtain ⟨D, cd, dd⟩ := take (A ∪ B ∪ C) 2 (by
    have := card_union_le A B; have := card_union_le (A ∪ B) C; omega)
  obtain ⟨u, v, uv, rfl⟩ := card_eq_two.mp cd
  simp only [disjoint_union_left, disjoint_insert_right, disjoint_singleton_right, mem_union, not_or] at abc dd
  exact ⟨A, B, C, u, v, by omega, by omega, by omega, ab, abc.1, abc.2, uv, dd.1.1.1, dd.1.1.2, dd.1.2,
    dd.2.1.1, dd.2.1.2, dd.2.2⟩

/-- The two weights of the chord in terms of the row size. -/
theorem coef (hn : n = 3*(d+1)-1) (a b : ℝ) :
    let x : ℝ := 1/((d+1 : ℕ):ℝ)
    ∃ K : ℝ, 0 < K ∧ (n.choose (d+1) * a) * star n 2 d + (n.choose d * b) * ((n-2).choose (d+1) : ℕ) -
      n.choose (d+1) * star n 2 d = K * d * ((5-2*x) * a + (4-2*x) * b - (5-2*x)) := by
  intro x
  obtain rfl : n = 3*d+2 := by omega
  have e1 := Nat.choose_succ_right_eq (3*d+2) d
  have e2 := Nat.choose_succ_right_eq (3*d) d
  have e3 := Nat.choose_mul_succ_eq (3*d) d
  have e4 := Nat.choose_mul_succ_eq (3*d+1) d
  rw [show 3*d+2-d = 2*(d+1) by omega, ← mul_assoc] at e1
  have e1 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) e1
  rw [show 3*d-d = 2*d by omega] at e2
  rw [show 3*d+1-d = 2*d+1 by omega] at e3
  rw [show 3*d+1+1-d = 2*d+2 by omega, show 3*d+1+1 = 3*d+2 by omega] at e4
  have le : (3*d).choose d ≤ (3*d+2).choose d := Nat.choose_le_choose d (by omega)
  have c0 : 0 < (3*d).choose d := Nat.choose_pos (by omega)
  have st : (Twin.star (3*d+2) 2 d : ℝ) = (3*d+2).choose d - (3*d).choose d := by
    unfold Twin.star; rw [show 3*d+2-2 = 3*d by omega, Nat.cast_sub le]
  rw [st, show 3*d+2-2 = 3*d by omega]
  have f1 : ((3*d+2).choose (d+1) : ℝ) = (3*d+2).choose d * 2 := by exact_mod_cast e1
  have f2 : ((3*d).choose (d+1) : ℝ) * (d+1) = (3*d).choose d * (2*d) := by exact_mod_cast e2
  have f3 : ((3*d).choose d : ℝ) * (3*d+1) = (3*d+1).choose d * (2*d+1) := by exact_mod_cast e3
  have f4 : ((3*d+1).choose d : ℝ) * (3*d+2) = (3*d+2).choose d * (2*d+2) := by exact_mod_cast e4
  have c1 : (0:ℝ) < (3*d).choose d := by exact_mod_cast c0
  rw [f1]
  set P : ℝ := (((3*d+2).choose d : ℕ) : ℝ)
  set Q : ℝ := (((3*d).choose d : ℕ) : ℝ)
  set T : ℝ := (((3*d+1).choose d : ℕ) : ℝ)
  set R : ℝ := (((3*d).choose (d+1) : ℕ) : ℝ)
  have dp : (0:ℝ) < d+1 := by positivity
  have dq : (0:ℝ) < 2*d+1 := by positivity
  have hR : R = Q * (2*d) / (d+1) := by rw [eq_div_iff dp.ne']; exact f2
  have hT : T = Q * (3*d+1) / (2*d+1) := by rw [eq_div_iff dq.ne']; exact f3.symm
  have hP : P = Q * (3*d+1) * (3*d+2) / ((2*d+1) * (2*(d+1))) := by
    rw [eq_div_iff (by positivity)]
    have := f4; rw [hT] at this; field_simp at this ⊢; linarith
  refine ⟨P * Q / (2*d+1), by rw [hP]; positivity, ?_⟩
  have hx : x = 1/((d:ℝ)+1) := by simp [x]
  have hq : P - Q = Q * (d * (5*d+3)) / ((2*d+1) * (2*(d+1))) := by rw [hP]; field_simp; ring
  rw [hx, hq, hR]
  clear_value P Q T R
  field_simp
  ring

/-- One arrangement gives the inequality, and its scores in the case of equality. -/
theorem at_slots (hn : n = 3*(d+1)-1) (hd : 2 ≤ d) (sg : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = d+1)
    (sh : IsLeftShifted H) (sub : H ⊆ eligible 3 (d+1) G) {A B C : Finset (Fin n)} {u v : Fin n}
    (S : Slots (d+1) A B C u v) :
    G.card * star n 2 d + H.card * (n-2).choose (d+1) ≤ n.choose (d+1) * star n 2 d ∧
    (G.card * star n 2 d + H.card * (n-2).choose (d+1) = n.choose (d+1) * star n 2 d →
      last (st (ig G) (ig H) A u v) (st (ig G) (ig H) B u v) (st (ig G) (ig H) C u v) = true) := by
  have F := fam_of (by omega) sg sh sub
  have uh : ∀ X ∈ H, X.card = d := fun X h => (elig (sub h)).1
  have c := core hn (by omega) F S
  have a := E_ig ug _ S.x
  have b := E_ig uh B (by have := S.c1; omega)
  obtain ⟨K, K0, e⟩ := coef hn (E fun π => ig G (pl (insert u A) π)) (E fun π => ig H (pl B π))
  rw [a, b] at e
  have d0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have Kd := mul_pos K0 d0
  refine ⟨?_, fun eq => ?_⟩
  · have := mul_nonneg Kd.le (sub_nonneg.mpr c.1)
    have : (G.card : ℝ) * star n 2 d + H.card * ((n-2).choose (d+1) : ℕ) ≤ n.choose (d+1) * star n 2 d := by linarith
    exact_mod_cast this
  · have eq' : (G.card : ℝ) * star n 2 d + H.card * ((n-2).choose (d+1) : ℕ) = n.choose (d+1) * star n 2 d := by
      exact_mod_cast eq
    rw [eq', sub_self] at e
    have z := (mul_eq_zero.mp e.symm).resolve_left Kd.ne'
    have p1 (X : Finset (Fin n)) : pl X 1 = X := by ext x; rw [mem_pl]; rfl
    have := c.2 (by linarith) 1
    simpa only [sp, p1, Equiv.Perm.one_apply] using this

theorem st_score (A : Finset (Fin n)) (u v : Fin n) : st (ig G) (ig H) A u v = score G H u v A := by
  unfold st score
  simp only [ig_one]

theorem at_three : AtThree := by
  intro n d hn hd G H sg ug sh sub eq u v A B C uv ca cb cc ua ub uc va vb vc ab ac bc
  have S : Slots (d+1) A B C u v := ⟨by omega, by omega, by omega, ab, ac, bc, uv, ua, ub, uc, va, vb, vc⟩
  have h := (at_slots hn hd sg ug sh sub S).2 eq
  simp only [st_score] at h
  have dec : ∀ x < 4, ∀ y < 4, ∀ z < 4, last x y z = true → allowed x y z := by
    intro x hx y hy z hz
    unfold allowed
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp [last, six']
  have lt (X) : score G H u v X < 4 := by rw [← st_score]; exact st_lt
  exact dec _ (lt A) _ (lt B) _ (lt C) h

/-- The two-layer inequality at three rows, at every rank. -/
theorem three : ThreeExclusion := by
  intro r hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  refine ⟨fun c => ?_⟩
  obtain ⟨A, B, C, u, v, S⟩ := slots_exist (n := 3*(d+1)-1) rfl
  exact c.above.not_ge (at_slots rfl (by omega) c.upper c.uniform c.lower c.sub S).1

theorem ls_three (r : ℕ) (hr : 3 ≤ r) : LSStatement 3 r := ChordCut.iff_empty.mpr (three r hr)

/-- No obstruction with matching number two. -/
theorem excludes_three (r : ℕ) (hr : 3 ≤ r) : Slice.Excludes 3 r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  exact (Slice.excludes_iff (by decide) (by omega)).mpr ((Slice.local_equivalence (by decide) (by omega)).mpr
    ⟨ls_three _ hr, tight at_three rfl (by omega)⟩)

#print axioms ls_three
#print axioms at_three
#print axioms excludes_three
end Erdos1020.Tri
