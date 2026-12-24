import Erdos1020General.TriPairs

/-! The three square bounds written out. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] {r d e : ℕ}

/-- Squared norm of the added-slot part on an upper triple. -/
def bq (r d : ℕ) : ℝ := ((1 + (r - 1) * sig r d) / r - del r d) / bet r d ^ 2
def bs (r d : ℕ) : ℝ := ((1 + r * sig r d) / (r+1) - del r d) / bet r d ^ 2
def mm (r d : ℕ) : ℝ := 1 - 2/((r+1) * bet r d)
def mu (r : ℕ) : ℝ := (r-1)/(r+1)
def xi (r d : ℕ) : ℝ := (1 + r * sig r d) / (r+1)

variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R X Y Z A B C W : Finset α} (hR : R.card = r)
  {a b m c : ℕ → Finset α → ℝ} (ha : ∀ d, Harm d (a d)) (hb : ∀ d, Harm d (b d))
  (hm : ∀ d, Harm d (m d)) (hc : ∀ d, Harm d (c d))
  (q : Equiv.Perm α → ℝ) (hq : ∀ π, q π ^ 2 = q π) {Q i : ℝ} (hQ : 0 < Q) (hi : 4*Q*i = 1)
include hN hr hR hq hQ hi

include ha hc in
theorem gg_bound (hX : X.card = r) (hY : Y.card = r) (hC : C.card + 1 = r)
    (xy : Disjoint X Y) (xc : Disjoint X C) (yc : Disjoint Y C) :
    0 ≤ Q * (E q - E q ^ 2) + ∑ d ∈ Icc 1 r, (E (fun π => q π * L X (a d) π) +
        E (fun π => q π * L Y (a d) π) + E (fun π => q π * T C (c d) π)) +
      i * ∑ d ∈ Icc 1 r, (2 * (1 + rho r d) * J (a d) (a d) R R +
        4 * del r d * rho r d * J (a d) (c d) R R + del r d * J (c d) (c d) R R) := by
  have := pair_bound hN hr hR (![fun _ => L X, fun _ => L Y, fun _ => T C] : Fin 3 → Dir α)
    ![![fun _ => 1, rho r, fun e => del r e * rho r e], ![rho r, fun _ => 1, fun e => del r e * rho r e],
      ![fun e => del r e * rho r e, fun e => del r e * rho r e, del r]] (by
      intro k l
      fin_cases k <;> fin_cases l
      · exact gLL hN hr hR hX
      · exact gLL_off hN hr hR hX hY xy
      · exact gLT_off hN hr hR hX hC xc
      · exact gLL_off hN hr hR hY hX xy.symm
      · exact gLL hN hr hR hY
      · exact gLT_off hN hr hR hY hC yc
      · exact Gr.symm hN hr hR (gLT_off hN hr hR hX hC xc)
      · exact Gr.symm hN hr hR (gLT_off hN hr hR hY hC yc)
      · exact gTT hN hr hR hC) (by
      intro k
      fin_cases k
      · exact mL hN hr hR hX
      · exact mL hN hr hR hY
      · exact mT hN hr hR hC) (fun d => ![a d, a d, c d]) (by
      intro d k
      fin_cases k
      · exact ha d
      · exact ha d
      · exact hc d) q hq hQ hi
  refine this.trans_eq ?_
  congr 1
  · congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [Fin.sum_univ_three]; rfl
  · congr 1
    refine sum_congr rfl fun d _ => ?_
    simp only [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [J_comm (c := c d) (c' := a d)]
    ring

include ha hb hm hc in
theorem gh_bound (hX : X.card = r) (hB : B.card + 1 = r) (hZ : Z.card = r)
    (xb : Disjoint X B) (xz : Disjoint X Z) (bz : Disjoint B Z) :
    0 ≤ Q * (E q - E q ^ 2) + ∑ d ∈ Icc 1 r, (E (fun π => q π * L X (a d) π) +
        E (fun π => q π * T B (b d) π) + E (fun π => q π * M r B Z d (m d) π) +
        E (fun π => q π * L Z (c d) π)) +
      i * ∑ d ∈ Icc 1 r, (J (a d) (a d) R R + del r d * J (b d) (b d) R R +
        bq r d * J (m d) (m d) R R + J (c d) (c d) R R +
        2 * del r d * rho r d * J (a d) (b d) R R + 2 * rho r d * J (a d) (m d) R R +
        2 * rho r d * J (a d) (c d) R R + 2 * del r d * rho r d * J (b d) (c d) R R -
        2 * rho r d * J (m d) (c d) R R) := by
  have ne : Z.Nonempty := by rw [← card_pos]; omega
  have ml := gML hN hr hR hX hB ne xb xz bz
  have mt := gMT hN hr hR hB ne bz
  have mc := gMC hN hr hR hB hZ bz
  have := pair_bound hN hr hR (![fun _ => L X, fun _ => T B, M r B Z, fun _ => L Z] : Fin 4 → Dir α)
    ![![fun _ => 1, fun e => del r e * rho r e, rho r, rho r],
      ![fun e => del r e * rho r e, del r, fun _ => 0, fun e => del r e * rho r e],
      ![rho r, fun _ => 0, bq r, fun e => - rho r e],
      ![rho r, fun e => del r e * rho r e, fun e => - rho r e, fun _ => 1]] (by
      intro k l
      fin_cases k <;> fin_cases l
      · exact gLL hN hr hR hX
      · exact gLT_off hN hr hR hX hB xb
      · exact Gr.symm hN hr hR ml
      · exact gLL_off hN hr hR hX hZ xz
      · exact Gr.symm hN hr hR (gLT_off hN hr hR hX hB xb)
      · exact gTT hN hr hR hB
      · exact Gr.symm hN hr hR mt
      · exact Gr.symm hN hr hR (gLT_off hN hr hR hZ hB bz.symm)
      · exact ml
      · exact mt
      · exact Gr.congr (gMM hN hr hR hB ne bz) fun e _ _ => by rw [hZ]; rfl
      · exact mc
      · exact Gr.symm hN hr hR (gLL_off hN hr hR hX hZ xz)
      · exact gLT_off hN hr hR hZ hB bz.symm
      · exact Gr.symm hN hr hR mc
      · exact gLL hN hr hR hZ) (by
      intro k
      fin_cases k
      · exact mL hN hr hR hX
      · exact mT hN hr hR hB
      · exact mM hN hr hR hB ne bz
      · exact mL hN hr hR hZ) (fun d => ![a d, b d, m d, c d]) (by
      intro d k
      fin_cases k
      · exact ha d
      · exact hb d
      · exact hm d
      · exact hc d) q hq hQ hi
  refine this.trans_eq ?_
  congr 1
  · congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [Fin.sum_univ_four]; rfl
  · congr 1
    refine sum_congr rfl fun d _ => ?_
    simp only [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [J_comm (c := b d) (c' := a d), J_comm (c := m d) (c' := a d), J_comm (c := c d) (c' := a d),
      J_comm (c := m d) (c' := b d), J_comm (c := c d) (c' := b d), J_comm (c := c d) (c' := m d)]
    ring

include ha hm hc in
theorem hh_bound (hA : A.card + 1 = r) (hB : B.card + 1 = r) (hW : W.card = r+1)
    (ab : Disjoint A B) (aw : Disjoint A W) (bw : Disjoint B W) :
    0 ≤ Q * (E q - E q ^ 2) + ∑ d ∈ Icc 1 r, (E (fun π => q π * T A (a d) π) +
        E (fun π => q π * T B (a d) π) + E (fun π => q π * M r A W d (m d) π) +
        E (fun π => q π * M r B W d (m d) π) + E (fun π => q π * U W (c d) π)) +
      i * ∑ d ∈ Icc 1 r, (2 * (del r d + del r d ^ 2 * rho r d) * J (a d) (a d) R R +
        4 * del r d * rho r d * J (a d) (m d) R R + 4 * del r d * rho r d * J (a d) (c d) R R +
        2 * (bs r d + rho r d * mm r d) * J (m d) (m d) R R -
        4 * rho r d * mu r * J (m d) (c d) R R + xi r d * J (c d) (c d) R R) := by
  have ne : W.Nonempty := by rw [← card_pos]; omega
  have ma := gMT hN hr hR hA ne aw
  have mb := gMT hN hr hR hB ne bw
  have mab := gMT_off hN hr hR hB hA ne ab.symm bw aw
  have mba := gMT_off hN hr hR hA hB ne ab aw bw
  have mm' := gMM_off hN hr hR hA hB hW ab aw bw
  have dg {A : Finset α} (hA : A.card + 1 = r) (aw : Disjoint A W) :
      Gr r R (M r A W) (M r A W) (bs r) :=
    Gr.congr (gMM hN hr hR hA ne aw) fun e _ _ => by rw [hW]; unfold bs; push_cast; ring
  have := pair_bound hN hr hR
    (![fun _ => T A, fun _ => T B, M r A W, M r B W, fun _ => U W] : Fin 5 → Dir α)
    ![![del r, fun e => del r e ^ 2 * rho r e, fun _ => 0, fun e => del r e * rho r e, fun e => del r e * rho r e],
      ![fun e => del r e ^ 2 * rho r e, del r, fun e => del r e * rho r e, fun _ => 0, fun e => del r e * rho r e],
      ![fun _ => 0, fun e => del r e * rho r e, bs r, fun e => rho r e * mm r e, fun e => - (mu r * rho r e)],
      ![fun e => del r e * rho r e, fun _ => 0, fun e => rho r e * mm r e, bs r, fun e => - (mu r * rho r e)],
      ![fun e => del r e * rho r e, fun e => del r e * rho r e, fun e => - (mu r * rho r e),
        fun e => - (mu r * rho r e), xi r]] (by
      intro k l
      fin_cases k <;> fin_cases l
      · exact gTT hN hr hR hA
      · exact gTT_off hN hr hR hA hB ab
      · exact Gr.symm hN hr hR ma
      · exact Gr.symm hN hr hR mba
      · exact gTU hN hr hR hA hW aw
      · exact gTT_off hN hr hR hB hA ab.symm
      · exact gTT hN hr hR hB
      · exact Gr.symm hN hr hR mab
      · exact Gr.symm hN hr hR mb
      · exact gTU hN hr hR hB hW bw
      · exact ma
      · exact mab
      · exact dg hA aw
      · exact mm'
      · exact gMU hN hr hR hA hW aw
      · exact mba
      · exact mb
      · exact Gr.symm hN hr hR mm'
      · exact dg hB bw
      · exact gMU hN hr hR hB hW bw
      · exact Gr.symm hN hr hR (gTU hN hr hR hA hW aw)
      · exact Gr.symm hN hr hR (gTU hN hr hR hB hW bw)
      · exact Gr.symm hN hr hR (gMU hN hr hR hA hW aw)
      · exact Gr.symm hN hr hR (gMU hN hr hR hB hW bw)
      · exact gUU hN hr hR hW) (by
      intro k
      fin_cases k
      · exact mT hN hr hR hA
      · exact mT hN hr hR hB
      · exact mM hN hr hR hA ne aw
      · exact mM hN hr hR hB ne bw
      · exact mU hN hr hR hW) (fun d => ![a d, a d, m d, m d, c d]) (by
      intro d k
      fin_cases k
      · exact ha d
      · exact ha d
      · exact hm d
      · exact hm d
      · exact hc d) q hq hQ hi
  refine this.trans_eq ?_
  congr 1
  · congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [Fin.sum_univ_five]; rfl
  · congr 1
    refine sum_congr rfl fun d _ => ?_
    simp only [Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [J_comm (c := m d) (c' := a d), J_comm (c := c d) (c' := a d), J_comm (c := c d) (c' := m d)]
    ring
#print axioms gg_bound
#print axioms gh_bound
#print axioms hh_bound
end Erdos1020.Tri
