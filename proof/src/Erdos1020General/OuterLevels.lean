import Erdos1020General.OuterNoise
import Erdos1020General.ExteriorLinear

/-! Normalize the common linear projection on the two exterior ranks and the variation of the mark means. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {l : ℕ} {D : Row l} {F : Fin l → Row n → ℝ} {a : Row n → ℝ} {Q : ℝ}

def labels (r : ℕ) (Q : ℝ) (a : Row n → ℝ) (i : Fin n) :=
  coeff r a i/(R r*Q)

def markValue (m r : ℕ) (Q : ℝ) (a : Row n → ℝ) (F : Fin l → Row n → ℝ) (i : Fin l) :=
  (mean r a-mean r (F i))/(xParam m*Q)

def deviation (r : ℕ) (a : Row n → ℝ) (F : Fin l → Row n → ℝ) (i : Fin l) (X : Row n) :=
  (F i X-a X)-(mean r (F i)-mean r a)

def residualAt (m r : ℕ) (c Q : ℝ) (a : Row n → ℝ) (F : Fin l → Row n → ℝ) :=
  noise m r c Q (rest r a) (deviation r a F)

def totalEnergy (m r : ℕ) (D : Row l) (a : Row n → ℝ) (F : Fin l → Row n → ℝ) :=
  cov r a a + (m:ℝ)^2*avg D (fun i => ip r (fun X => F i X-a X) (fun X => F i X-a X))

theorem labels_sum (r : ℕ) (Q : ℝ) (a : Row n → ℝ) : ∑ i, labels r Q a i = 0 := by
  simp only [labels,← sum_div,sum_coeff,zero_div]

theorem labels_lin (r : ℕ) (Q : ℝ) (a : Row n → ℝ) (X : Row n) :
    lin (labels r Q a) X = linPart r a X/(R r*Q) := by
  simp only [lin,labels,linPart,← sum_div]

theorem scale_variance (h : Shape n m r) (c : Fin n → ℝ) :
    R r^2*variance r c = omegaR m r*variance (r-1) c := by
  rw [variance,variance,← mul_assoc,h.linear_scale,mul_assoc]

theorem labels_gram (h : Shape n m r) (p : 0 < Q) (a : Row n → ℝ) :
    linearGram r a a = omegaR m r*Q^2*variance (r-1) (labels r Q a) := by
  have hr := h.hr
  have hn := h.room
  have u := Rpos h.hr
  have e := scale_variance h (labels r Q a)
  rw [mul_right_comm _ (Q^2),← e,Exterior.gram_variance (by omega) (by omega)]
  simp only [variance,labels,div_pow,← sum_div]
  field_simp

theorem labels_K (h : Shape n m r) (p : 0 < Q) (a : Row n → ℝ) (hx : X ∈ space (r-1) (Fin n)) :
    K r univ (linPart r a) X = -(xParam m*Q)*lin (labels r Q a) X := by
  have u := Rpos h.hr
  have hn := h.room
  have z : (univ \ X).card = n-(r-1) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_powersetCard.mp hx).2]
  rw [labels_lin,K,linPart,restricted_lin _ (show r ≤ (univ \ X).card by omega),z,← ratio_one,h.rt,
    lin,sum_outside,sum_coeff,zero_sub,lin]
  field_simp

theorem mark_zero (hD : D.Nonempty) (hf : ∀ X, avg D (fun i => F i X) = a X) (m r : ℕ) (Q : ℝ) :
    avg D (markValue m r Q a F) = 0 := by
  unfold markValue mean
  rw [price_div,avg_sub,avg_const hD,avg_swap D]
  simp only [hf,sub_self,zero_div]

theorem deviation_zero (hD : D.Nonempty) (hf : ∀ X, avg D (fun i => F i X) = a X) (r : ℕ) (X : Row n) :
    avg D (fun i => deviation r a F i X) = 0 := by
  unfold deviation mean
  rw [avg_sub,avg_sub,avg_sub,hf,avg_const hD,avg_const hD,avg_swap D]
  simp only [hf,sub_self]

theorem deviation_van (hn : r ≤ n) (a : Row n → ℝ) (F : Fin l → Row n → ℝ) (i : Fin l) :
    Van univ r 1 (deviation r a F i) := by
  apply Van.centered
  have v : (layer r (univ : Row n)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  unfold deviation
  rw [avg_sub,avg_sub,avg_const v]
  exact sub_self _

#print axioms labels_sum
#print axioms labels_lin
#print axioms scale_variance
#print axioms labels_gram
#print axioms labels_K
#print axioms mark_zero
#print axioms deviation_zero
#print axioms deviation_van
end Erdos1020.Slice.Traces.Outer
