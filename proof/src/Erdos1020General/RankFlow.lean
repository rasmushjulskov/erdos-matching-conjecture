import Erdos1020General.RankScale
import Erdos1020General.RankQuote

/-! Centering the linear field at a parent. The same flux admits a deletion expression with a sign and an insertion expression with a small remainder. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {Y : Row n}

def Z (m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  extend Y (slack m r G H)

def w (m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  Z m r G H Y / inclusion m r

def eps (m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  -avgSlack m r G H-extend Y (tail m r G H)

def flow (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X Y : Row n) :=
  extend Y (linear m r G H)-odds m r*Outer.increment (linear m r G H) X Y

def noise (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X Y : Row n) :=
  eps m r G H Y+odds m r*Outer.increment (tail m r G H) X Y

theorem odds_more (m : ℕ) (hr : 3 ≤ r) :
    (1+odds m r)*inclusion m r = odds m r := by
  linarith only [odds_id hr m]

theorem w_id (hm : 2 ≤ m) (hr : 3 ≤ r) (G : Family n) (H : Row n → ℝ) (Y : Row n) :
    inclusion m r * w m r G H Y = Z m r G H Y :=
  mul_div_cancel₀ _ (incl_pos hm hr).ne'

variable (f : Frame m r M T)
include f

theorem lin_extend (c : Fin n → ℝ) (hc : ∑ i, c i = 0)
    (hy : Y ∈ space (r-1) (Fin n)) :
    extend Y (lin c) = gap m r * lin c Y := by
  have hm := f.hm
  have hr := f.hr
  have h : lin c Yᶜ = -lin c Y := by
    change lin c (univ \ Y) = _
    rw [lin,sum_outside,hc,zero_sub,lin]
  have e := outside f hy
  rw [extend_lin (by rw [e]; exact Nat.mul_pos (by omega) (by omega)),h,e,Nat.cast_mul,gap]
  ring

theorem label_extend (G : Family n) (H : Row n → ℝ) (hy : Y ∈ space (r-1) (Fin n)) :
    extend Y (linear m r G H) = gap m r*linear m r G H Y :=
  lin_extend f _ (label_zero _ _ _ _) hy

theorem z_eps (G : Family n) (H : Row n → ℝ) (hy : Y ∈ space (r-1) (Fin n)) :
    extend Y (linear m r G H) = Z m r G H Y+eps m r G H Y := by
  have v := card_pos.mpr (Clip.space_free f.within hy)
  have he := extend_constant (Y := Y) v (avgSlack m r G H)
  unfold Z eps tail extend
  unfold extend at he
  rw [avg_sub,avg_sub,he]
  ring

theorem flow_delete (G : Family n) (H : Row n → ℝ) (hy : Y ∈ space (r-1) (Fin n)) (X) :
    let L := linear m r G H
    flow m r G H X Y = gap m r / normF m r * (L X - r*(L X-L Y)) := by
  have h := odds_id f.hr m
  have d := sub_pos.mpr (incl_lt f.hr m)
  have q : (1+odds m r)*gap m r = r*gap m r/normF m r := by
    apply mul_right_cancel₀ d.ne'
    rw [mul_assoc, mul_comm (gap m r) (1-inclusion m r), ← mul_assoc]
    have a : (1+odds m r)*(1-inclusion m r) = 1 := by linarith only [h]
    rw [a,one_mul,failure f.hr]
    have g := Ordered.Sections.factor_pos m r
    have hr := f.hr
    unfold normF
    field_simp
  dsimp only [flow,Outer.increment]
  rw [label_extend f G H hy]
  have e := odds_eq f.hr m
  linear_combination linear m r G H Y * q - linear m r G H X * e

theorem flow_insert (G : Family n) (H : Row n → ℝ) (hy : Y ∈ space (r-1) (Fin n)) (X) :
    flow m r G H X Y = odds m r*(w m r G H Y-slack m r G H X)+noise m r G H X Y := by
  have e : (1+odds m r)*Z m r G H Y = odds m r*w m r G H Y := by
    rw [← w_id f.hm f.hr,← mul_assoc,odds_more m f.hr]
  unfold flow noise Outer.increment
  rw [z_eps f G H hy]
  unfold eps
  unfold tail
  linarith only [e]

#print axioms flow_delete
#print axioms flow_insert
end Erdos1020.Slice.Traces.Low
