import Erdos1020General.PeakRemoval
import Erdos1020General.SectionLost

/-! Normalize the upper test once. Every label, including the first and the last, has the same bounds on the free disjoint residual. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n}

def scaled (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (lowWeight (m+1) r)⁻¹ * upperTest m r G H X

def cost (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  weight m r * (1+rate n r) * higherLoss m r G H

theorem coord_scaled (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    coord r univ (scaled m r G H) = label m r G H := by
  ext i
  have hr : 1 ≤ r := by have := p.hr; omega
  rw [label_formula hr p.within,siteMean_link hr,coord,card_univ,Fintype.card_fin]
  unfold Traces.link scaled mean space
  rw [avg_mul_left,avg_mul_left]
  ring

theorem diff_size (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let f := scaled m r G H
    ip r (diff r univ f) (diff r univ f) = higherLoss m r G H := by
  have hr : 1 ≤ r := by have := p.hr; omega
  have sz : r < (univ : Row n).card := by simpa using p.within
  have vl : dot (layer r univ) (lin (label m r G H)) (lin (label m r G H)) =
      energy m r G H := by
    rw [energy,variance_eq hr p.within (label_zero _ _ _ _)]
    simp only [dot,mean,space,sq]
  dsimp only
  rw [ip,space,splitting hr sz,coord_scaled p,vl,higherLoss,cov,ip,mean,space]
  unfold scaled
  simp only [dot,mul_mul_mul_comm (lowWeight (m+1) r)⁻¹ (upperTest _ _ _ _ _)
    (lowWeight (m+1) r)⁻¹,avg_mul_left]
  ring

theorem free_bound (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    let S := ground a
    let u := offRest r a (scaled m r G H)
    Slice.factor S.card r (r-1) 2 * dot (layer r S) u u ≤
      (xParam m)^2 * cost m r G H := by
  have hm := p.hm
  have hr := p.hr
  have po := p.ground
  have h := free_cost a (by omega : 1 ≤ r) (show 2*r < n by
    have := Nat.mul_le_mul_right r hm
    rw [po,Nat.add_mul,one_mul]; omega) (scaled m r G H)
  rw [diff_size p] at h
  have x := rate_pos (by omega) p.within
  have l := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg (xParam m)) (weight_nn a hm hr po))
  dsimp only
  rw [weight_factor a hm hr po,cost]
  unfold offRest
  rw [scale,comm,scale]
  apply le_trans _ (l.trans_eq (by ring))
  exact le_of_eq (by field_simp)

theorem free_forms (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    let S := ground a
    let t := r-1
    let g := residue r a (scaled m r G H)
    let d := (xParam m)^2 * cost m r G H
    dot (layer t S) g g ≤ d ∧
    dot (layer t S) (grad t S g) g ≤ 2*d ∧
    dot (layer t S) (damp t S g) (damp t S g) ≤ (xParam m)^2*d := by
  have s := steps a p.hm p.hr p.ground
  have hr := p.hr
  have po := p.ground
  have u := off_van a (by omega : 1 ≤ r) (show 2*r < n by
    have := Nat.mul_le_mul_right r p.hm
    rw [po,Nat.add_mul,one_mul]; omega) (scaled m r G H)
  have f := s.forms u
  have l := free_bound p a G H
  have i : r + (r-1) ≤ (ground a).card := by have := s.room; omega
  exact ⟨(cross_bound i 2 _ u).trans l, f.1.trans (mul_le_mul_of_nonneg_left l (by norm_num)),
    f.2.trans (mul_le_mul_of_nonneg_left l (sq_nonneg _))⟩

#print axioms coord_scaled
#print axioms diff_size
#print axioms free_bound
#print axioms free_forms
end Erdos1020.Slice.Traces.Peak
