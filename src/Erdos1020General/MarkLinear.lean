import Erdos1020General.MarkCeiling

/-! Sums against arbitrary label weights. Taking powers as weights
gives the formulas for link and budget matrices, even at power zero. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s : ℕ} {M T X : Row n}

def withMark (s : ℕ) (M T : Row n) (F : Fin n → Row n → ℝ) :=
  avg M fun i => avg (layer (s-1) T) fun Y => F i (insert i Y)

theorem one_block (s : ℕ) (M T : Row n) (f : Row n → ℝ) :
    block s 1 M f T = withMark s M T (fun _ => f) := by
  rw [block,layer,powersetCard_one,K5M2.avg_map]
  simp [withMark]

theorem sum_label (sub : X ⊆ T) (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * atLabel i X = lin u X := by
  simp only [atLabel,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,lin]

theorem link_lin (hs : 1 ≤ s) (T : Row n) (f : Row n → ℝ) (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * ((s:ℝ)/T.card * link s f T i) =
      avg (layer s T) (fun X => f X * lin u X) := by
  have a : ∀ i ∈ T, u i*((s:ℝ)/T.card*link s f T i) =
      avg (layer s T) (fun X => u i*(f X*atLabel i X)) := by
    intro i hi
    rw [avg_mul_left,site_avg hi hs]
  rw [sum_congr rfl a,← K5M2.avg_sum_fn (layer s T) T (fun i X => u i*(f X*atLabel i X))]
  refine avg_congr fun X hx => ?_
  simp_rw [mul_left_comm (u _) (f X),← mul_sum,sum_label (mem_powersetCard.mp hx).1]

theorem sum_links (hs : 1 ≤ s) (hT : 1 ≤ T.card) (f : Row n → ℝ) (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * link s f T i =
      (T.card:ℝ)/s * avg (layer s T) (fun X => f X * lin u X) := by
  rw [← link_lin hs]
  simp_rw [mul_left_comm (u _) ((s:ℝ)/T.card),← mul_sum,
    ← mul_assoc,div_mul_div_cancel₀ (show (s:ℝ) ≠ 0 by positivity),div_self
      (show (T.card:ℝ) ≠ 0 by positivity),one_mul]

theorem mark_lin (s : ℕ) (M T : Row n) (f : Row n → ℝ) (u : Fin n → ℝ) :
    avg M (fun i => u i * lastCost s i f T) =
      withMark s M T (fun i X => u i*(1-f X)) := by
  simp only [withMark,avg_mul_left,lastCost]
  rfl

theorem hit_lin (hd : Disjoint M T) (hs : 2 ≤ s) (f : Row n → ℝ) (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * hitCost s M f T i =
      withMark s M T (fun j X => (1-f X)*(lin u X-u j)) := by
  unfold hitCost
  rw [link_lin (by omega : 1 ≤ s-1),withMark,avg_swap]
  refine avg_congr fun X hx => ?_
  rw [failed,← avg_mul_right]
  refine avg_congr fun j hj => ?_
  have miss := disjoint_left.mp (hd.mono_right (mem_powersetCard.mp hx).1) hj
  simp only [lin,sum_insert miss,add_sub_cancel_left]

def markedLink (s : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) (i : Fin n) :=
  avg M fun j => link (s-1) (fun X => f (insert j X)) T i

theorem marked_lin (hd : Disjoint M T) (hs : 2 ≤ s) (hT : 1 ≤ T.card) (f : Row n → ℝ)
    (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * markedLink s M f T i =
      (T.card:ℝ)/((s-1:ℕ):ℝ) * withMark s M T (fun j X => f X*(lin u X-u j)) := by
  unfold markedLink withMark
  simp_rw [← avg_mul_left]
  rw [← K5M2.avg_sum_fn M T (fun i j => u i*link (s-1) (fun X => f (insert j X)) T i)]
  refine avg_congr fun j hj => ?_
  rw [sum_links (by omega : 1 ≤ s-1) hT,avg_mul_left]
  congr 1
  refine avg_congr fun X hx => ?_
  have miss := disjoint_left.mp (hd.mono_right (mem_powersetCard.mp hx).1) hj
  simp only [lin,sum_insert miss,add_sub_cancel_left]

#print axioms sum_links
#print axioms mark_lin
#print axioms hit_lin
#print axioms marked_lin
end Erdos1020.Slice.Traces
