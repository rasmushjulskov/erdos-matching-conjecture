import Erdos1020General.TriExpand

/-! The square bound for each of the three pairs of disjoint rows. The
directions are free harmonic arrays. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] {r d e : ℕ} {c c' : Finset α → ℝ}

abbrev Dir (α : Type*) := ℕ → (Finset α → ℝ) → Equiv.Perm α → ℝ
def bet (r d : ℕ) : ℝ := 1 - del r d
/-- The part of an added slot of `C` that is orthogonal to the row `B`. -/
def M (r : ℕ) (B C : Finset α) : Dir α := fun d c π => (P B C c π - T B c π) / bet r d

def Gr (r : ℕ) (R : Finset α) (D D' : Dir α) (κ : ℕ → ℝ) : Prop :=
  ∀ d e c c', Harm d c → Harm e c' → 1 ≤ d → d ≤ r → 1 ≤ e → e ≤ r →
    E (fun π => D d c π * D' e c' π) = κ e * J c c' R R
def Mean0 (r : ℕ) (D : Dir α) : Prop := ∀ d c, Harm d c → 1 ≤ d → d ≤ r → E (D d c) = 0

theorem bet_pos (h0 : 1 ≤ d) (hd : d ≤ r) : 0 < bet r d := by
  have a : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have b : (d:ℝ) ≤ r := by exact_mod_cast hd
  have c : (0:ℝ) < d := by exact_mod_cast h0
  have : bet r d = d * (3*r-d) / (2*r^2) := by unfold bet del; field_simp; ring
  rw [this]
  have : (0:ℝ) < 3*r-d := by linarith
  positivity

section
variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R : Finset α} (hR : R.card = r)
  {D D' P' T' : Dir α} {κ κ' : ℕ → ℝ}
include hN hr hR

theorem Gr.symm (g : Gr r R D D' κ) : Gr r R D' D κ := by
  intro d e c c' h h' d0 hd e0 he
  rw [E_congr fun π => mul_comm _ _, g e d c' c h' h e0 he d0 hd, J_comm]
  rcases eq_or_ne d e with rfl | ne
  · rfl
  · rw [J_zero hN hr h h' hd he ne hR]; ring

omit hN hr hR in
theorem Gr.congr (g : Gr r R D D' κ) (h : ∀ e, 1 ≤ e → e ≤ r → κ e = κ' e) : Gr r R D D' κ' := by
  intro d e c c' h1 h2 d0 hd e0 he
  rw [g d e c c' h1 h2 d0 hd e0 he, h e e0 he]

theorem Gr.diff {B C : Finset α} (g : Gr r R (fun _ => P B C) D κ) (g' : Gr r R (fun _ => T B) D κ') :
    Gr r R (M r B C) D fun e => (κ e - κ' e) / bet r e := by
  intro d e c c' h h' d0 hd e0 he
  rw [E_congr (Y := fun π => (bet r d)⁻¹ * (P B C c π * D e c' π - T B c π * D e c' π))
    fun π => by unfold M; ring, E_mul, E_sub, g d e c c' h h' d0 hd e0 he,
    g' d e c c' h h' d0 hd e0 he]
  rcases eq_or_ne d e with rfl | ne
  · ring
  · rw [J_zero hN hr h h' hd he ne hR]; ring

theorem gram_square {m : ℕ} (D : Fin m → Dir α) (κ : Fin m → Fin m → ℕ → ℝ)
    (g : ∀ k l, Gr r R (D k) (D l) (κ k l)) (c : ℕ → Fin m → Finset α → ℝ)
    (hc : ∀ d k, Harm d (c d k)) :
    E (fun π => (∑ d ∈ Icc 1 r, ∑ k, D k d (c d k) π)^2) =
      ∑ d ∈ Icc 1 r, ∑ k, ∑ l, κ k l d * J (c d k) (c d l) R R := by
  refine E_square _ _ _ ?_ ?_
  · intro d hd k l
    rw [mem_Icc] at hd
    exact g k l d d _ _ (hc d k) (hc d l) hd.1 hd.2 hd.1 hd.2
  · intro d hd e he ne k l
    rw [mem_Icc] at hd he
    rw [g k l d e _ _ (hc d k) (hc e l) hd.1 hd.2 he.1 he.2,
      J_zero hN hr (hc d k) (hc e l) hd.2 he.2 ne hR, mul_zero]

theorem pair_bound {m : ℕ} (D : Fin m → Dir α) (κ : Fin m → Fin m → ℕ → ℝ)
    (g : ∀ k l, Gr r R (D k) (D l) (κ k l)) (g0 : ∀ k, Mean0 r (D k))
    (c : ℕ → Fin m → Finset α → ℝ) (hc : ∀ d k, Harm d (c d k))
    (q : Equiv.Perm α → ℝ) (hq : ∀ π, q π ^ 2 = q π) {Q i : ℝ} (hQ : 0 < Q) (hi : 4*Q*i = 1) :
    0 ≤ Q * (E q - E q ^ 2) + ∑ d ∈ Icc 1 r, ∑ k, E (fun π => q π * D k d (c d k) π) +
      i * ∑ d ∈ Icc 1 r, ∑ k, ∑ l, κ k l d * J (c d k) (c d l) R R := by
  have z : E (fun π => ∑ d ∈ Icc 1 r, ∑ k, D k d (c d k) π) = 0 := by
    simp_rw [E_sum]
    refine sum_eq_zero fun d hd => sum_eq_zero fun k _ => ?_
    rw [mem_Icc] at hd
    exact g0 k d _ (hc d k) hd.1 hd.2
  have := complete q _ hq z hQ hi
  rw [gram_square hN hr hR D κ g c hc] at this
  convert this using 3
  rw [E_congr fun π => by rw [mul_sum]]
  rw [E_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [E_congr fun π => by rw [mul_sum]]
  rw [E_sum]
end

section
variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R X A B C : Finset α} (hR : R.card = r)
include hN hr hR

theorem gLL (hX : X.card = r) : Gr r R (fun _ => L X) (fun _ => L X) fun _ => 1 :=
  fun _ _ _ _ h h' _ hd _ he => LL hN hr h h' hd he hR hX
theorem gLL_off (hX : X.card = r) (hC : C.card = r) (dis : Disjoint X C) :
    Gr r R (fun _ => L X) (fun _ => L C) (rho r) :=
  fun _ _ _ _ h h' _ hd _ he => LL_off hN hr h h' hd he hR hX hC dis
theorem gLT_off (hX : X.card = r) (hB : B.card + 1 = r) (dis : Disjoint X B) :
    Gr r R (fun _ => L X) (fun _ => T B) (fun e => del r e * rho r e) :=
  fun _ _ _ _ h h' _ hd _ he => LT_off hN hr h h' hd he hR hX hB dis
theorem gTT (hB : B.card + 1 = r) : Gr r R (fun _ => T B) (fun _ => T B) (del r) :=
  fun _ _ _ _ h h' _ hd _ he => TT hN hr h h' hd he hR hB
theorem gTT_off (hA : A.card + 1 = r) (hB : B.card + 1 = r) (dis : Disjoint A B) :
    Gr r R (fun _ => T A) (fun _ => T B) (fun e => del r e ^ 2 * rho r e) :=
  fun _ _ _ _ h h' _ hd _ he => TT_off hN hr h h' hd he hR hA hB dis

/-- An added slot against a disjoint upper row. -/
theorem gML (hX : X.card = r) (hB : B.card + 1 = r) (hC : C.Nonempty) (dis : Disjoint X B)
    (d1 : Disjoint X C) (d2 : Disjoint B C) : Gr r R (M r B C) (fun _ => L X) (rho r) := by
  refine Gr.congr (Gr.diff hN hr hR
    (Gr.symm hN hr hR fun _ _ _ _ h h' _ hd _ he => LP_off hN hr h h' hd he hR hX hB hC dis d1 d2)
    (Gr.symm hN hr hR (gLT_off hN hr hR hX hB dis))) fun e e0 he => ?_
  have := (bet_pos e0 he).ne'
  field_simp; unfold bet; ring

theorem gMT (hB : B.card + 1 = r) (hC : C.Nonempty) (d2 : Disjoint B C) :
    Gr r R (M r B C) (fun _ => T B) fun _ => 0 := by
  refine Gr.congr (Gr.diff hN hr hR
    (Gr.symm hN hr hR fun _ _ _ _ h h' _ hd _ he => TP_in hN hr h h' hd he hR hB hC d2)
    (gTT hN hr hR hB)) fun e _ _ => ?_
  rw [sub_self, zero_div]

/-- An added slot against the row it was taken from. -/
theorem gMC (hB : B.card + 1 = r) (hC : C.card = r) (d2 : Disjoint B C) :
    Gr r R (M r B C) (fun _ => L C) fun e => - rho r e := by
  refine Gr.congr (Gr.diff hN hr hR
    (Gr.symm hN hr hR fun _ _ _ _ h h' _ hd _ he => LP_one hN hr h h' hd he hR hC hB d2)
    (Gr.symm hN hr hR (gLT_off hN hr hR hC hB d2.symm))) fun e e0 he => ?_
  have := (bet_pos e0 he).ne'
  field_simp; unfold bet; ring

theorem gMM (hB : B.card + 1 = r) (hC : C.Nonempty) (d2 : Disjoint B C) :
    Gr r R (M r B C) (M r B C)
      fun e => ((1 + (C.card - 1) * sig r e) / C.card - del r e) / bet r e ^ 2 := by
  have t := gMT hN hr hR hB hC d2
  have p : Gr r R (fun _ => P B C) (M r B C) _ := Gr.symm hN hr hR (Gr.diff hN hr hR
    (fun _ _ _ _ h h' _ hd _ he => PP hN hr h h' hd he hR hB hC d2)
    (fun _ _ _ _ h h' _ hd _ he => TP_in hN hr h h' hd he hR hB hC d2))
  refine Gr.congr (Gr.diff hN hr hR p (Gr.symm hN hr hR t)) fun e e0 he => ?_
  have := (bet_pos e0 he).ne'
  field_simp; ring

theorem gMT_off (hA : A.card + 1 = r) (hB : B.card + 1 = r) (hC : C.Nonempty)
    (dis : Disjoint A B) (d1 : Disjoint A C) (d2 : Disjoint B C) :
    Gr r R (M r B C) (fun _ => T A) (fun e => del r e * rho r e) := by
  refine Gr.congr (Gr.diff hN hr hR
    (Gr.symm hN hr hR fun _ _ _ _ h h' _ hd _ he => TP_off hN hr h h' hd he hR hA hB hC dis d1 d2)
    (Gr.symm hN hr hR (gTT_off hN hr hR hA hB dis))) fun e e0 he => ?_
  have := (bet_pos e0 he).ne'
  field_simp; unfold bet; ring

theorem gMM_off (hA : A.card + 1 = r) (hB : B.card + 1 = r) (hC : C.card = r+1)
    (dis : Disjoint A B) (d1 : Disjoint A C) (d2 : Disjoint B C) :
    Gr r R (M r A C) (M r B C) (fun e => rho r e * (1 - 2/((r+1) * bet r e))) := by
  have ne : C.Nonempty := by rw [← card_pos]; omega
  have p : Gr r R (fun _ => P A C) (M r B C) _ := Gr.symm hN hr hR (Gr.diff hN hr hR
    (Gr.symm hN hr hR fun _ _ _ _ h h' _ hd _ he => PP_off hN hr h h' hd he hR hA hB ne dis d1 d2)
    (fun _ _ _ _ h h' _ hd _ he => TP_off hN hr h h' hd he hR hB hA ne dis.symm d2 d1))
  refine Gr.congr (Gr.diff hN hr hR p (Gr.symm hN hr hR (gMT_off hN hr hR hA hB ne dis d1 d2)))
    fun e e0 he => ?_
  have := (bet_pos e0 he).ne'
  have q : (r:ℝ)+1 ≠ 0 := by positivity
  rw [hC]; push_cast
  have x : del r e = 1 - bet r e := by unfold bet; ring
  rw [x]; field_simp; ring

theorem gTU (hA : A.card + 1 = r) (hC : C.card = r+1) (d1 : Disjoint A C) :
    Gr r R (fun _ => T A) (fun _ => U C) (fun e => del r e * rho r e) :=
  fun _ _ _ _ h h' _ hd _ he => TU hN hr h h' hd he hR hA hC d1
theorem gUU (hC : C.card = r+1) :
    Gr r R (fun _ => U C) (fun _ => U C) (fun e => (1 + r * sig r e) / (r+1)) :=
  fun _ _ _ _ h h' _ hd _ he => UU hN hr h h' hd he hR hC
theorem gMU (hA : A.card + 1 = r) (hC : C.card = r+1) (d1 : Disjoint A C) :
    Gr r R (M r A C) (fun _ => U C) (fun e => - ((r-1)/(r+1) * rho r e)) := by
  refine Gr.congr (Gr.diff hN hr hR
    (fun _ _ _ _ h h' _ hd _ he => PU hN hr h h' hd he hR hA hC d1)
    (gTU hN hr hR hA hC d1)) fun e e0 he => ?_
  have := (bet_pos e0 he).ne'
  have q : (r:ℝ)+1 ≠ 0 := by positivity
  have x : del r e = 1 - bet r e := by unfold bet; ring
  rw [x]; field_simp; ring

theorem mL (hX : X.card = r) : Mean0 r fun _ => L X :=
  fun _ _ h d0 hd => E_L_upper hN hr h d0 hd hX
theorem mT (hB : B.card + 1 = r) : Mean0 r fun _ => T B :=
  fun _ _ h d0 hd => E_T_zero hN hr h d0 hd hB
theorem mU (hC : C.card = r+1) : Mean0 r fun _ => U C :=
  fun _ _ h d0 hd => E_U_zero hN hr h d0 hd hC
theorem mM (hB : B.card + 1 = r) (hC : C.Nonempty) (d2 : Disjoint B C) : Mean0 r (M r B C) := by
  intro d c h d0 hd
  rw [E_congr (Y := fun π => (bet r d)⁻¹ * (P B C c π - T B c π)) fun π => by unfold M; ring,
    E_mul, E_sub, E_P_zero hN hr h d0 hd hB hC d2, E_T_zero hN hr h d0 hd hB]
  ring
end
#print axioms gMM_off
#print axioms pair_bound
#print axioms gMU
end Erdos1020.Tri
