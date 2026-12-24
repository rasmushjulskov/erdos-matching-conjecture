import Erdos1020General.RankMiss
import Erdos1020General.MarkOrdered
import Erdos1020General.MarkMeans

/-! Center the lower degrees at the last one. Subtract the last marked coefficient on both sides of the label cut. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

def degrees (r : ℕ) (H : Row n → ℝ) := Traces.link (r-1) H univ

theorem degree_range (f : Frame m r M T) (p : Pair (m+1) r G H) (ha : Final i) (j : Fin n) :
    lastMean r i H ≤ degrees r H j ∧ degrees r H j ≤ 1 := by
  have hr := f.hr
  have hn := f.within
  refine ⟨?_,(avg_range fun X _ => p.range (insert j X)).2⟩
  rcases eq_or_ne j i with e|e
  · subst j; exact le_rfl
  exact ordered_links (f := H) (fun _ _ _ _ h _ _ => p.dec.compare h)
    (by omega : 1 ≤ r-1) (by rw [card_univ,Fintype.card_fin];omega)
    (mem_univ _) (mem_univ _) (ha j e)

theorem degree_sum (hr : 2 ≤ r) (hn : r < n) (H : Row n → ℝ) :
    ∑ j, degrees r H j = n*mean (r-1) H := by
  have k : 1 ≤ (univ : Row n).card := by simp; omega
  have h := sum_links (by omega : 1 ≤ r-1) k H (fun _ => 1)
  have e : (avg (layer (r-1) univ) (fun X => H X * lin (fun _ => 1) X)) =
      mean (r-1) H * ((r-1:ℕ):ℝ) := by
    unfold mean space
    rw [← avg_mul_right]
    exact avg_congr fun X hx => by simp [lin,(mem_powersetCard.mp hx).2]
  rw [e,card_univ,Fintype.card_fin] at h
  simp only [one_mul] at h
  unfold degrees
  rw [h]
  have z : 0 < r-1 := by omega
  field_simp

theorem degree_center (hr : 2 ≤ r) (hn : r < n) {c : Fin n → ℝ}
    (hc : ∑ i, c i = 0) (H : Row n → ℝ) (p z : ℝ) :
    ∑ i, (c i-z)*(degrees r H i-p) =
      (n:ℝ)/((r-1:ℕ):ℝ)*ip (r-1) H (lin c)-z*(n*(mean (r-1) H-p)) := by
  have k : 1 ≤ (univ : Row n).card := by simp;omega
  have e : ∑ i, c i*degrees r H i = (n:ℝ)/((r-1:ℕ):ℝ)*ip (r-1) H (lin c) := by
    simpa only [degrees,ip,dot,space,card_univ,Fintype.card_fin] using sum_links (by omega : 1 ≤ r-1) k H c
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,e,hc,degree_sum hr hn H,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem split_center (f : Frame m r M T) {c : Fin n → ℝ} {z p : ℝ} (s : Separates M T c z)
    (H : Row n → ℝ) (h : ∀ i, p ≤ degrees r H i ∧ degrees r H i ≤ 1) :
    ∑ i, (c i-z)*(degrees r H i-p) ≤ m*(avg M c-z)*(1-p) := by
  let J := fun i => (c i-z)*(degrees r H i-p)
  have a : ∑ i ∈ M, J i ≤ ∑ i ∈ M, (c i-z)*(1-p) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sub_le_sub_right (h i).2 p)
      (sub_nonneg.mpr (s.1 i hi))
  have b : ∑ i ∈ T, J i ≤ 0 := sum_nonpos fun i hi =>
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (s.2 i hi)) (sub_nonneg.mpr (h i).1)
  change ∑ i, J i ≤ _
  rw [← f.all,sum_union f.order.disjoint]
  apply (add_le_of_le_of_nonpos a b).trans
  rw [← sum_mul,sum_sub_distrib,K5M2.sum_eq_card_mul_avg,sum_const,nsmul_eq_mul,f.size,← mul_sub]

#print axioms degree_sum
#print axioms degree_center
#print axioms split_center
end Erdos1020.Slice.Traces.Low
