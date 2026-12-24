import Erdos1020General.PeakSection

/-! Projection after removing any label. The higher-degree residual
can only decrease under a new least-squares fit on the off section.
Subtract its bound from the exact variance decomposition. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}

def energyOff (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  let L := lin (minus m r a G H)
  dot (layer r (ground a)) L L

def throughVar (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  let g := part a (scaled m r G H)
  let D := layer (r-1) (ground a)
  dot D g g - (avg D g)^2

def chi (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  (1+rate n r)*(Peak.shift m r G H a)^2 + throughVar m r a G H

theorem chi_nonneg (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    0 ≤ chi m r a G H := by
  apply add_nonneg (mul_nonneg (by unfold rate; positivity) (sq_nonneg _))
  have hr := p.hr
  have room := Peak.room p a
  let g := part a (scaled m r G H)
  have f := splitting (by omega : 1 ≤ r-1) (by omega : r-1 < (ground a).card) g
  exact le_trans (EMC.Spec.nonneg ..) (f.le.trans (sub_le_self _ (EMC.Spec.nonneg ..)))

theorem full_variance (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let f := scaled m r G H
    ip r f f - (mean r f)^2 = energy m r G H + higherLoss m r G H := by
  have hr : 1 ≤ r := by have := p.hr; omega
  have sz : r < (univ : Row n).card := by simpa using p.within
  have vl : dot (layer r univ) (lin (label m r G H)) (lin (label m r G H)) =
      energy m r G H := by
    rw [energy,variance_eq hr p.within (label_zero _ _ _ _)]
    simp only [dot,mean,space,sq]
  dsimp only
  rw [← diff_size p,ip,ip,mean,space,splitting hr sz,coord_scaled p,vl,add_sub_cancel]

theorem off_variance (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    let f := scaled m r G H
    let D := layer r (ground a)
    dot D f f - (avg D f)^2 =
      (1+rate n r)*(energy m r G H+higherLoss m r G H)-rate n r*chi m r a G H := by
  let f := scaled m r G H
  have e : dot (layer r (ground a)) f f =
      ip r f f+rate n r*(ip r f f-dot (layer (r-1) (ground a)) (part a f) (part a f)) :=
    layer_split a (by have := p.hr; omega) (extra_room p).le (fun X => f X * f X)
  dsimp only [chi,throughVar]
  rw [e,off_average p,on_average p,← full_variance p]
  unfold f
  ring

theorem projection (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    let v := energy m r G H
    let V := energyOff m r a G H
    v+rate n r*(v-chi m r a G H) ≤ V ∧
      V ≤ (1+rate n r)*(v+higherLoss m r G H) := by
  have hr : 1 ≤ r := by have := p.hr; omega
  have u := free_cost a hr (extra_room p) (scaled m r G H)
  have e := splitting hr (Peak.room p a) (scaled m r G H)
  rw [off_variance p] at e
  dsimp only at u
  rw [diff_size p] at u
  have nn := EMC.Spec.nonneg (layer r (ground a)) (Peak.diff r (ground a) (scaled m r G H))
  rw [e] at nn u
  have q := mul_nonneg (show 0 ≤ rate n r by unfold rate; positivity) (chi_nonneg p a G H)
  dsimp only [energyOff,minus]
  constructor
  · linarith only [u]
  linarith only [nn,q]

#print axioms full_variance
#print axioms off_variance
#print axioms projection
end Erdos1020.Slice.LinkPrice
