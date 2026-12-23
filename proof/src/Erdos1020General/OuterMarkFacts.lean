import Erdos1020General.OuterExperiment

/-! Transfer both point estimates to the centred coefficients on the renumbered exterior slice. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {q : ℕ} {e : Fin q ↪ Fin n}

theorem size_of_image (im : univ.map e = T) : q = T.card := by
  rw [← im,card_map,card_univ,Fintype.card_fin]

theorem shape_image (p : Frame m r M T) (im : univ.map e = T) : Shape q m r :=
  (size_of_image im).symm ▸ shape p

theorem mean_mark (p : Frame m r M T) (im : univ.map e = T) (G : Family n) (H : Row n → ℝ)
    (i : Fin n) : mean r (pull e (atMark m r M T G H i)) = atMark m r M T G H i T := by
  have t := p.room
  rw [mean_pull im,atMark,field_mean (by omega)]

theorem mean_bar (p : Frame m r M T) (im : univ.map e = T) (G : Family n) (H : Row n → ℝ) :
    mean r (pull e (markMean m r M T G H)) = markMean m r M T G H T := by
  have t := p.room
  rw [mean_pull im]
  unfold markMean atMark
  rw [avg_swap]
  simp only [field_mean (by omega : r ≤ T.card)]

theorem bar_price (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    markMean m r M T G H T+xParam m*shiftAvg m r M T G H = price m r := by
  rw [mul_comm (xParam m),shift_avg p,bar_eq p]
  ring

theorem image_coeff (p : Frame m r M T) (im : univ.map e = T)
    (G : Family n) (H : Row n → ℝ) (i : Fin q) :
    (observe m r M T G H e).a i = labelVal m r M T G H (e i) := by
  have hr := p.hr
  have ht := p.room
  have sz := size_of_image im
  dsimp only [observe,report,labels]
  rw [Exterior.coeff_eq (by omega) (by omega),siteMean_link (by omega),
    link_pull im,mean_bar p im,labelVal,show inflation q r = inflation T.card r by rw [sz]]

theorem image_shift (p : Frame m r M T) (im : univ.map e = T)
    (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    (observe m r M T G H e).S i = offset m r M T G H i := by
  dsimp only [observe,report,markValue]
  rw [mean_bar p im,mean_mark p im,shift_diff p,offset,mul_div_mul_left _ _ (x_pos p.hm).ne']

theorem order_image (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement (m+1) (r-1)) (im : univ.map e = T) (pos : 0 < delta m r M T G H T) :
    (observe m r M T G H e).OrderedAt m r (report m r M T G H) := by
  intro j
  rw [image_coeff p im]
  constructor
  · intro z i hi
    rw [image_shift p im]
    exact label_order p o hi (image_mem im j) pos z
  rw [show inflation q r = inflation T.card r by rw [size_of_image im]]
  exact label_cap p o (image_mem im j) ls pos

#print axioms shape_image
#print axioms mean_bar
#print axioms bar_price
#print axioms image_coeff
#print axioms image_shift
#print axioms order_image
end Erdos1020.Slice.Traces.Outer
