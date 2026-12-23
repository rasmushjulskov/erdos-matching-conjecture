import Erdos1020General.PeakSingleton

/-! Apply the negative part before taking differences. Pairwise estimates avoid choosing any slope on a tie. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def neg (u : Row n → ℝ) (X : Row n) := max (-u X) 0

def half (L F : Row n → ℝ) (X : Row n) := L X + 1/2*F X

theorem clip_pair (a b : ℝ) :
    let d := max (-b) 0 - max (-a) 0
    0 ≤ d*(a-b-d) := by
  dsimp only
  rcases le_total (-b) 0 with hb|hb <;> rcases le_total (-a) 0 with ha|ha
  · rw [max_eq_right hb,max_eq_right ha,sub_self,zero_mul]
  · rw [max_eq_right hb,max_eq_left ha]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · rw [max_eq_left hb,max_eq_right ha]
    exact mul_nonneg (by linarith) (by linarith)
  · rw [max_eq_left hb,max_eq_left ha]
    exact le_of_eq (by ring)

theorem clip_cost {a b L F : ℝ} (e : a-b = L+F) :
    (L+1/2*F)*(max (-b) 0 - max (-a) 0) ≤ (L+3/4*F)^2 := by
  have v := clip_pair a b
  dsimp only at v
  rw [e] at v
  nlinarith only [v,sq_nonneg (max (-b) 0-max (-a) 0-(L+3/4*F))]

theorem weighted_cost {a b L F s t : ℝ} (e : a-b = L+F) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    -(s*t)*((L+1/2*F)*(max (-a) 0-max (-b) 0)) ≤
      ((s+t)*s)*(L*L) + ((s+t)*t*(9/16))*(F*F) := by
  have d := mul_le_mul_of_nonneg_left (clip_cost e) (mul_nonneg hs ht)
  nlinarith only [d,sq_nonneg (s*L-t*(3/4*F))]

variable {α : Type*} {D : Finset α} {s t : ℝ}

theorem clipped_cov (ne : D.Nonempty) (U L F : α → ℝ) (m₀ : ℝ)
    (u : ∀ i ∈ D, U i = m₀ + L i + F i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    -(s*t)*pairCov D (fun i => L i + 1/2*F i) (fun i => max (-U i) 0) ≤
      ((s+t)*s)*pairCov D L L + ((s+t)*t*(9/16))*pairCov D F F := by
  have e := avg_mono (A := D) fun i hi => avg_mono (A := D) fun j hj =>
    weighted_cost (show U j-U i = (L j-L i)+(F j-F i) by rw [u i hi,u j hj];ring) hs ht
  simp only [show ∀ j i, (L j-L i)+1/2*(F j-F i) = (L j+1/2*F j)-(L i+1/2*F i)
    from fun _ _ => by ring,avg_add,avg_mul_left] at e
  have a := pair_double ne L L
  have b := pair_double ne F F
  have c := pair_double ne (fun i => L i+1/2*F i) (fun i => max (-U i) 0)
  rw [a,b,c] at e
  linarith

theorem pair_nn (ne : D.Nonempty) (f : α → ℝ) : 0 ≤ pairCov D f f := by
  have q : 0 ≤ avg D (fun i => avg D (fun j => (f j-f i)*(f j-f i))) := by
    exact div_nonneg (sum_nonneg fun i _ =>
      div_nonneg (sum_nonneg fun j _ => mul_self_nonneg _) (by positivity)) (by positivity)
  rw [pair_double ne] at q
  linarith

#print axioms clip_cost
#print axioms clipped_cov
#print axioms pair_nn
end Erdos1020.Slice.Traces.Peak
