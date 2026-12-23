import Erdos1020General.OuterSuccess

/-! Write the original total variance and the two terms of the linear correction on the renumbered exterior slice. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {q : ℕ} {e : Fin q ↪ Fin n} {Y : Row q}

theorem image_energy (p : Frame m r M T) (im : univ.map e = T)
    (G : Family n) (H : Row n → ℝ) :
    totalEnergy m r M (pull e (markMean m r M T G H)) (fun i => pull e (atMark m r M T G H i)) =
      energy m r M T G H := by
  have t := (shape_image p im).room
  rw [energy_eq p,totalEnergy,← centered_square (by omega),mean_bar p im]
  congr 1
  · exact mean_pull im r fun X => (markMean m r M T G H X-markMean m r M T G H T)^2
  congr 1
  rw [normCost,avg_swap (layer r T)]
  refine avg_congr fun i _ => ?_
  simp only [ip,dot,← sq]
  exact mean_pull im r fun X => (atMark m r M T G H i X-markMean m r M T G H X)^2

theorem image_delta (p : Frame m r M T) (im : univ.map e = T)
    (G : Family n) (H : Row n → ℝ) (hy : Y ∈ space r (Fin q)) :
    pull e (delta m r M T G H) Y = xi m r-((1-lowerFail m r)/R r * pull e (ind G) Y+
      lowerFail m r*nested (r-1) (pull e H) Y)-pull e (markedLoss m r M T G H) Y := by
  have hr := p.hr
  have j := price_eq p.hm (by omega : 2 ≤ r)
  rw [fail_eq p.hm (by omega)] at j
  have l : (1-lowerFail m r)/R r = lowerFail m r*price m r := by
    rw [div_eq_iff (Rpos hr).ne',R]; linarith only [j]
  rw [← nested_pull,l]
  unfold pull
  rw [delta_eq p,exteriorHit,full (image_row im hy),nested]
  ring

theorem xi_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < xi m r := by
  rw [xi_eq hm hr]
  have z : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  exact add_pos zero_lt_one (div_pos (sub_pos.mpr (lower_lt hm (by omega))) z)

theorem image_correction (p : Frame m r M T) (o : OnLine (m+1) r G H) (g : Guards m r)
    {e : Fin q ↪o Fin n} (im : univ.map e.toEmbedding = T) (u : 0 < mass m r G H T) :
    linearGram r (pull e.toEmbedding (ind G)) (pull e.toEmbedding (delta m r M T G H)) ≤
      (report m r M T G H).unit m r := by
  have hr := p.hr
  have hn := (shape_image p im).room
  have a := lower_lt p.hm (by omega : 2 ≤ r)
  apply correction (by omega) (by omega) (pull_dec e (decreasing_ind o.shifted))
    (pull_dec e o.dec) (div_pos (sub_pos.mpr a) (Rpos hr))
    (lower_pos p.hm (by omega)).le (xi_pos p.hm hr).le _ _ (fun Y hy => image_delta p im G H hy)
  · exact fun Y hy => (ranges p o.toPair (image_row im hy)).1
  rw [mean_pull im,marked_mean p]
  exact offered p o g u

theorem image_test (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (im : univ.map e = T) :
    let a := pull e (markMean m r M T G H)
    let d := pull e (delta m r M T G H)
    let g := pull e (ind G)
    ip r (K r univ a) g+xParam m*ip r (K r univ d) g ≤
      (mean r a+xParam m*shiftAvg m r M T G H)*mean r g := by
  dsimp only
  rw [mean_bar p im,bar_price p,ip,ip,← scale,← Spec.add,mean,← avg_mul_left]
  refine avg_mono fun Y hy => ?_
  dsimp only
  rw [K_pull im,K_pull im]
  have e1 : K r T (markMean m r M T G H) (Y.map e) + xParam m*K r T (delta m r M T G H) (Y.map e)
      = K r T (off m r M T G H) (Y.map e) := by
    rw [K,K,← avg_mul_left,← avg_add,K]
    refine avg_congr fun X _ => ?_
    rw [delta,mul_div_cancel₀ _ (x_pos p.hm).ne']
    ring
  rw [e1,pull]
  by_cases a : Y.map e ∈ G
  · have j := off_pos p o ls (image_row im hy) a
    rw [slack,le_div_iff₀ (x_pos p.hm),zero_mul] at j
    exact mul_le_mul_of_nonneg_right (sub_nonneg.mp j) (ind_range _ _).1
  simp [ind,a]

#print axioms image_energy
#print axioms image_delta
#print axioms xi_pos
#print axioms image_correction
#print axioms image_test
end Erdos1020.Slice.Traces.Outer
