import Erdos1020General.OuterPull

/-! Transport the spectral bounds back to both tests of the smaller matching problem. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {q l : ℕ} {e : Fin q ↪ Fin n} {a : Row n → ℝ} {D : Row l} {F : Fin l → Row n → ℝ}

theorem left_energy (h : Shape n m r) {Q : ℝ} (p : 0 < Q) (D : Row l)
    (a : Row n → ℝ) (F : Fin l → Row n → ℝ) :
    ip r (rest r a) (rest r a) ≤ totalEnergy m r D a F-
      omegaR m r*Q^2*variance (r-1) (labels r Q a) := by
  have hn := h.room
  have hr := h.hr
  rw [rest_pair (by omega) (by rw [Fintype.card_fin]; omega),labels_gram h p,totalEnergy]
  exact sub_le_sub_right (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (div_nonneg (sum_nonneg fun _ _ => nonneg _ _) (by positivity)))) _

theorem residual_mean (h : Shape n m r) (a : Row n → ℝ) (F : Fin l → Row n → ℝ)
    (c Q : ℝ) (i : Fin l) :
    mean (r-1) (residualAt m r c Q a F i) = c := by
  have hr := h.hr
  have hn := h.room
  have v := van_rest (by omega : 0 < r) (by rw [Fintype.card_fin]; omega) a
  have u := deviation_van (by omega : r ≤ n) a F i
  have t : r-1+r ≤ (univ : Row n).card := by simp; omega
  have d : (space (r-1) (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  unfold residualAt noise residual mean
  have j (f : Row n → ℝ) : avg (space (r-1) (Fin n)) (K r univ f) = avg (layer r univ) f :=
    avg_disj_marginal _ _ _ t f
  rw [avg_sub,avg_const d,price_div,j]
  unfold blendAt
  rw [avg_add,v.mean (by decide),u.mean (by decide),add_zero,zero_div,sub_zero]

theorem get_net (p : Frame m r M T) (im : univ.map e = T)
    (z : 0 < delta m r M T G H T) :
    let b := observe m r M T G H e
    let v := report m r M T G H
    0 ≤ b.tail m r v ∧ b.norm r ≤ v.shiftCost^2+factorCost m r v.Q (b.tail m r v) ∧
      b.derivative r ≤ 2*factorCost m r v.Q (b.tail m r v) := by
  have h := shape_image p im
  have y := net_main (a := pull e (markMean m r M T G H))
    (F := fun i => pull e (atMark m r M T G H i)) h z (mark_ne p) (fun _ => rfl)
    (report m r M T G H).shiftCost
  dsimp only at y
  rw [image_energy p im] at y
  exact y

theorem get_signal (p : Frame m r M T) (o : OnLine (m+1) r G H) (g : Guards m r)
    (ls : LSStatement m r) {e : Fin q ↪o Fin n} (im : univ.map e.toEmbedding = T)
    (u : 0 < mass m r G H T) (z : 0 < delta m r M T G H T) :
    let b := observe m r M T G H e.toEmbedding
    let v := report m r M T G H
    ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      v.E-omegaR m r*v.Q^2*b.V r ≤ A^2 → v.u*(1-v.u) ≤ B^2 →
      omegaR m r*(v.Q-v.bar)*v.u ≤ R r*v.Q*b.Y+xParam m*v.unit m r+
        xParam m/omegaR m r*(A+xParam m*(xi m r/2))*B := by
  intro b v A B ha hb eA eB
  have h := shape_image p im
  have l := left_energy h z M (pull e.toEmbedding (markMean m r M T G H))
    (fun i => pull e.toEmbedding (atMark m r M T G H i))
  rw [image_energy p im] at l
  have y : Probability r (pull e.toEmbedding (ind G)) := fun _ _ => ind_range _ _
  have f := y.variance_bound
  rw [mean_pull im] at f
  have j := signal h z ha hb (xi_pos p.hm p.hr).le
    ((mean_pull im r _).trans (delta_mean p G H)) (l.trans eA) (f.trans eB)
    (fun _ hy => (ranges p o.toPair (image_row im hy)).2) (image_test p o.toPair ls im)
    (image_correction p o g im u)
  rw [mean_pull im] at j
  exact j

#print axioms left_energy
#print axioms residual_mean
#print axioms get_net
#print axioms get_signal
end Erdos1020.Slice.Traces.Outer
