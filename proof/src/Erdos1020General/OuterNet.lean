import Erdos1020General.OuterLevels

/-! Deduct both the common linear projection and the variance of the mark means before estimating either error. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {l : ℕ} {D : Row l} {F : Fin l → Row n → ℝ} {a : Row n → ℝ} {Q : ℝ}

def MS (D : Row l) (S : Fin l → ℝ) := avg D (fun i => S i^2)
def unspent (m r : ℕ) (Q E V S : ℝ) := E-omegaR m r*Q^2*V-Q^2*S

theorem dev_ip (h : Shape n m r) (p : 0 < Q) (a : Row n → ℝ) (F : Fin l → Row n → ℝ)
    (i : Fin l) :
    (m:ℝ)^2*ip r (deviation r a F i) (deviation r a F i) =
    (m:ℝ)^2*ip r (fun X => F i X-a X) (fun X => F i X-a X)-Q^2*markValue m r Q a F i^2 := by
  have hn := h.room
  have hm := h.hm
  have u : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  have e := shift_square u (fun X => F i X-a X)
  rw [avg_sub] at e
  simp only [ip,dot,← sq,deviation,mean,markValue,xParam,e]
  field_simp
  ring

theorem net_eq (h : Shape n m r) (p : 0 < Q) (D : Row l) (a : Row n → ℝ)
    (F : Fin l → Row n → ℝ) :
    netCost m r D (rest r a) (deviation r a F) = unspent m r Q (totalEnergy m r D a F)
      (variance (r-1) (labels r Q a)) (MS D (markValue m r Q a F)) := by
  have hn := h.room
  have hr := h.hr
  have v : r < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  rw [netCost,rest_pair (by omega) v,labels_gram h p,← avg_mul_left]
  simp only [dev_ip h p,avg_mul_left,avg_sub,unspent,MS,totalEnergy]
  ring

theorem net_nonneg (m r : ℕ) (D : Row l) (a : Row n → ℝ) (U : Fin l → Row n → ℝ) :
    0 ≤ netCost m r D a U := by
  apply add_nonneg (nonneg _ _)
  exact mul_nonneg (sq_nonneg _) (div_nonneg (sum_nonneg fun i _ => nonneg _ _) (by positivity))

theorem net_main (h : Shape n m r) (p : 0 < Q) (hD : D.Nonempty)
    (hf : ∀ X, avg D (fun i => F i X) = a X) (c : ℝ) :
    let E := totalEnergy m r D a F
    let V := variance (r-1) (labels r Q a)
    let S := MS D (markValue m r Q a F)
    let Y := residualAt m r c Q a F
    let e := unspent m r Q E V S
    0 ≤ e ∧ (avg D fun i => ip (r-1) (Y i) (Y i)) ≤ c^2+factorCost m r Q e ∧
      (avg D fun i => cut (r-1) (Y i)) ≤ 2*factorCost m r Q e := by
  dsimp only
  rw [← net_eq h p]
  have hn := h.room
  have hr := h.hr
  exact ⟨net_nonneg _ _ _ _ _,noise_bound h hD
    (van_rest (by omega) (by rw [Fintype.card_fin]; omega) a)
    (deviation_zero hD hf r) (fun i _ => deviation_van (by omega) a F i) c Q⟩

theorem residual_identity (h : Shape n m r) (p : 0 < Q) (a : Row n → ℝ)
    (F : Fin l → Row n → ℝ) (i : Fin l) (c : ℝ) (hx : X ∈ space (r-1) (Fin n)) :
    lin (labels r Q a) X + markValue m r Q a F i + residualAt m r c Q a F i X =
      c+(mean r a-K r univ (F i) X)/(xParam m*Q) := by
  have hn := h.room
  have x := x_pos h.hm
  have u : (layer r (univ \ X)).Nonempty := by
    refine powersetCard_nonempty.mpr ?_
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_powersetCard.mp hx).2]
    omega
  rw [residualAt,noise,residual,markValue]
  have e : K r univ (blendAt (rest r a) (deviation r a F i)) X =
      K r univ (F i) X-mean r (F i)-K r univ (linPart r a) X := by
    unfold K blendAt rest deviation
    rw [avg_add,avg_sub,avg_sub,avg_sub,avg_sub,avg_const u,avg_const u]
    ring
  rw [e,labels_K h p a hx]
  field_simp
  ring

#print axioms dev_ip
#print axioms net_eq
#print axioms net_nonneg
#print axioms net_main
#print axioms residual_identity
end Erdos1020.Slice.Traces.Outer
