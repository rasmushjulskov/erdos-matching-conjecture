import Erdos1020General.PencilActual

/-! The average of each product in the local calculation is a spectral entry. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

variable (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
include p

theorem ls_first (f : Row n → ℝ) :
    ip r (lin (label m r G H)) f = linearGram r (scaled m r G H) f := by
  have a := p.hr
  rw [gram_right (by omega) p.within,linear p]

theorem ls_disjoint (f : Row n → ℝ) :
    ip r (lin (label m r G H)) (D r f) = linearGram r (scaled m r G H) f := by
  have a := p.hr
  have h : mean r (lin (label m r G H)) = 0 := by
    rw [linear_mean p.within.le,lin,label_zero,mul_zero]
  rw [swap,disjoint_lin (by omega) p.room_all,cov,h,mul_zero,sub_zero,swap,ls_first p]

theorem observes :
    Observes r (observe m r G H) (actual m r G H) (record m r G H) := by
  have hr := p.hr
  let f := scaled m r G H
  let g := gapField r G H
  refine ⟨?_,mean_D p.room_all f,mean_D p.room_all g,?_,gap_mean p.within.le G H,
    ?_,ls_disjoint p G H f,ls_disjoint p G H g,ls_first p G H f,ls_first p G H g,
    rfl,rfl,rfl,swap r f (D r f),swap r g (D r f),?_,swap r g (D r g)⟩
  · change mean r (lin (label m r G H)) = _
    rw [linear_mean p.within.le,lin,label_zero,mul_zero]
  · have u : (space r (Fin n)).Nonempty :=
      powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; exact p.within.le)
    simp only [restore_D p]
    simp only [actual,mean,avg_sub,avg_const u]
  · change ip r (lin (label m r G H)) (lin (label m r G H)) =
      linearGram r (scaled m r G H) (scaled m r G H)
    rw [linearGram,linear p]
  · exact (swap r f (D r g)).trans (D_symmetric (by omega) p.within g f)

#print axioms ls_first
#print axioms ls_disjoint
#print axioms observes
end Erdos1020.Slice.Traces.Pencil
