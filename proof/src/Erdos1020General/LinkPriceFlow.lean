import Erdos1020General.LinkPriceResponse

/-! The two descriptions of the translated insertion flow. The parent
mean of the linear part is d times its unextended value. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}
variable {X Y : Row n}

def remainder (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  residue r a (scaled m r G H)

def bar (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  parent (r-1) (ground a) (remainder m r a G H)

def flow (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (X Y : Row n) :=
  let L := linearOff m r a G H
  (1+duration m r)*(gap m r*L Y)-duration m r*L X

def noise (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (X Y : Row n) :=
  duration m r*remainder m r a G H X-(1+duration m r)*bar m r a G H Y

theorem flow_delete (hr : 3 ≤ r) (m : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    (X Y : Row n) :
    let L := linearOff m r a G H
    flow m r a G H X Y =
      gap m r/width m r*(L X-((r:ℝ)-1)*(L X-L Y)) := by
  have b := one_pos.trans_le (width_ge m hr)
  have f : (1+duration m r)*gap m r = ((r:ℝ)-1)*gap m r / width m r := by
    have d := sub_pos.mpr (lam_lt m hr)
    have h : (0:ℝ) < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
    have q : (1+duration m r)*(1-lam m r) = 1 := by linarith only [duration_id m hr]
    rw [failure m hr,← mul_div_assoc,div_eq_iff h.ne',one_mul] at q
    rw [← q]
    field_simp
  dsimp only [flow]
  rw [← mul_assoc,f,duration_eq m hr]
  ring

theorem linear_avg (p : Frame m r M T) (hy : Y ∈ parents r a) (G : Family n) (H : Row n → ℝ) :
    avg (ground a \ Y) (fun i => linearOff m r a G H (insert i Y)) =
      gap m r*linearOff m r a G H Y := by
  have hr := p.hr
  have room := Peak.room p a
  rw [linearOff,← parent_eq (by omega : 1 ≤ r-1) (by omega) hy,
    parent_lin (by omega) (by omega) hy (minus_zero p a G H),shrink_eq p]

theorem bar_avg (p : Frame m r M T) (hy : Y ∈ parents r a) (G : Family n) (H : Row n → ℝ) :
    avg (ground a \ Y) (fun i => remainder m r a G H (insert i Y)) = bar m r a G H Y := by
  have hr := p.hr
  have room := Peak.room p a
  exact (parent_eq (by omega : 1 ≤ r-1) (by omega) hy _).symm

theorem field_eq (p : Frame m r M T) (hx : X ∈ children r a) (G : Family n) (H : Row n → ℝ) :
    U m r a G H X = Peak.center m r a G H + linearOff m r a G H X + remainder m r a G H X :=
  on_field p G H hx

theorem mean_eq (p : Frame m r M T) (hy : Y ∈ parents r a) (G : Family n) (H : Row n → ℝ) :
    zed m r a G H Y =
      Peak.center m r a G H + gap m r * linearOff m r a G H Y + bar m r a G H Y := by
  have hr := p.hr
  have h := Peak.room p a
  have t : 1 ≤ r-1 := by omega
  have ne := outside_nonempty t (by omega) hy
  rw [← zed_avg p hy,avg_congr (fun _ hi => field_eq p (extended t hy hi) G H),
    avg_add,avg_add,avg_const ne,linear_avg p hy,bar_avg p hy]

theorem flow_insert (p : Frame m r M T) (hx : X ∈ children r a) (hy : Y ∈ parents r a)
    (G : Family n) (H : Row n → ℝ) (q : ℝ) :
    Peak.center m r a G H+q+flow m r a G H X Y =
      duration m r * (w m r a G H q Y-(U m r a G H X+q)) + noise m r a G H X Y := by
  have e : (1+duration m r)*(zed m r a G H Y+q) = duration m r*w m r a G H q Y := by
    rw [← w_id p,← mul_assoc,duration_id m p.hr]
  rw [mean_eq p hy] at e
  dsimp only [flow,noise]
  rw [field_eq p hx]
  linarith only [e]

#print axioms flow_delete
#print axioms linear_avg
#print axioms mean_eq
#print axioms flow_insert
end Erdos1020.Slice.LinkPrice
