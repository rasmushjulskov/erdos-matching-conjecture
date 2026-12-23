import Erdos1020General.TriTotal
import Erdos1020General.TriTail

/-! The means of two shifted families satisfy one quadratic inequality. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type} [Fintype α] [DecidableEq α] {r d : ℕ}

theorem form_J (R : Finset α) (w : Wt ℝ) (c : Sc ℝ) (Y : Co (Finset α → ℝ)) :
    form (prJ R) w c Y = E fun π => form rpr w c (Y.map fun z => L R z π) := by
  have p (c : ℝ) (a b : Finset α → ℝ) : prJ R c a b = E fun π => rpr c (L R a π) (L R b π) := by
    unfold prJ rpr J; rw [E_mul]
  have a (X Y : Equiv.Perm α → ℝ) : E X + E Y = E fun π => X π + Y π := (E_add X Y).symm
  simp only [form, fSingle, fPair, fGG, fGH, fHH, p, a]
  refine E_congr fun π => ?_
  simp only [dGG, dGH, mGH, dHH, mHH, L_add, L_smul, Co.map, smul_eq_mul]

theorem fill_J (R : Finset α) (w : Wt ℝ) (c : Sc ℝ) (f : Fre ℝ) (Y : Co (Finset α → ℝ)) (π) :
    (fill w c f Y).map (fun z => L R z π) = fill w c f (Y.map fun z => L R z π) := by
  simp only [fill, dGG, dGH, mGH, dHH, mHH, L_add, L_smul, Co.map, smul_eq_mul]

/-- The part from the means alone is nonpositive at the weights of the certificate. -/
theorem cst_le [LT α] (irr : ∀ x y : α, x < y → x ≠ y) (hN : Fintype.card α = 3*r-1) (hr : 3 ≤ r)
    {g h : Finset α → ℝ} (F : Fam r g h) {A0 A1 A2 : Finset α} {u v : α} (S : Slots r A0 A1 A2 u v) :
    cst (wX (1/r)) (mom g h A0 A1 A2 u v) ≤ 0 := by
  have h1 : 1 ≤ r := by omega
  obtain ⟨zg, hg, eg⟩ := expand hN h1 g
  obtain ⟨zh, hh, eh⟩ := expand_low hN h1 h
  obtain ⟨zp, hp, ep⟩ := expand hN h1 fun X => g X * out r g X
  obtain ⟨zq, hq, eq⟩ := expand hN h1 fun X => g X * out (r-1) h X
  obtain ⟨zs, hs, es⟩ := expand_low hN h1 fun A => h A * out r g A
  obtain ⟨zk, hk, ek⟩ := expand_low hN h1 fun A => h A * out (r-1) h A
  have H : Setup r g h A0 A1 A2 u v zg zh zp zq zs zk := ⟨S, hg, hh, hp, hq, hs, hk, eg, eh, ep, eq, es, ek⟩
  have sc := linear_shifted hN (by omega) F.hs hh S.c0 (eh _ S.c0) irr
  set w := wX (1/r) with hw
  have f (d) : ∃ f : Fre ℝ, d ∈ Icc 1 r → ∀ y : Co ℝ, 0 ≤ form rpr w (scR w r d) (fill w (scR w r d) f y) := by
    by_cases hd : d ∈ Icc 1 r
    · rw [mem_Icc] at hd
      obtain ⟨f, hf⟩ := pos_all hr hd.1 hd.2
      exact ⟨f, fun _ => hf⟩
    · exact ⟨⟨0, 0, 0, 0⟩, fun h => absurd h hd⟩
  choose f hf using f
  let Y (d : ℕ) : Co (Finset α → ℝ) := fill w (scR w r d) (f d)
    ⟨zg d, zh d, zp d, zq d, zs d, zk d, 0, 0, 0, 0⟩
  have q1 : 0 < w.q1 := by simp [hw, wX, wts, Wt.map, vz, Po.ev]
  have q2 : 0 < w.q2 := by simp [hw, wX, wts, Wt.map, vz, Po.ev]
  have q3 : 0 < w.q3 := by simp [hw, wX, wts, Wt.map, vz, Po.ev]
  obtain ⟨x0, x1⟩ := x_le hr
  have hI : 0 ≤ w.I := by
    simp only [hw, wX, wts, Wt.map, vz, Po.ev]; push_cast
    generalize (1:ℝ)/r = x at x0 x1
    nlinarith [mul_nonneg x0.le x0.le, mul_nonneg (mul_nonneg x0.le x0.le) x0.le]
  have hJ : 0 ≤ w.J := by
    simp only [hw, wX, wts, Wt.map, vz, Po.ev]; push_cast
    generalize (1:ℝ)/r = x at x0 x1
    nlinarith [sq_nonneg (x - 1/4)]
  have M := master hN h1 S.x F H rfl sc w q1 q2 q3 hI hJ (u1 := fun d => (Y d).u1) (u2 := fun d => (Y d).u2)
    (u3 := fun d => (Y d).u3) (u4 := fun d => (Y d).u4)
    (fun d => by
      simp only [Y, fill, dGG]
      repeat first | exact hg d | exact hh d | exact hp d | apply Harm.add | apply Harm.smul)
    (fun d => by
      simp only [Y, fill, dGH, mGH]
      repeat first | exact hg d | exact hh d | exact hq d | exact hs d | apply Harm.add | apply Harm.smul)
    (fun d => by
      simp only [Y, fill, dGH, mGH]
      repeat first | exact hg d | exact hh d | exact hq d | exact hs d | apply Harm.add | apply Harm.smul)
    (fun d => by
      simp only [Y, fill, dHH, mHH]
      repeat first | exact hg d | exact hh d | exact hk d | apply Harm.add | apply Harm.smul)
  have P : 0 ≤ ∑ d ∈ Icc 1 r, form (prJ (insert u A0)) w (scR w r d) (Y d) := by
    refine sum_nonneg fun d hd => ?_
    rw [form_J]
    refine E_nonneg fun π => ?_
    simp only [Y]
    rw [fill_J]
    exact hf d hd _
  have := P.trans M
  linarith
#print axioms cst_le
end Erdos1020.Tri
