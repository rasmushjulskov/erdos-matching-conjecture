import Erdos1020General.PeakThrough

/-! The through-label displacement remains orthogonal to the disjoint residual. This saves the mixed square in the error. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n} {Y : Row n}

def remainder (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  residue r a (scaled m r G H) Y - lo r (n-r) * lin (plus m r a G H) Y

def varianceCap (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  (lo r (n-r))^2*allowance m r a G H + (xParam m)^2*cost m r G H

def noise (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  1/2*Real.sqrt (varianceCap m r a G H)

theorem field (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
    (hy : Y ∈ layer (r-1) (ground a)) :
    U m r a G H Y = center m r a G H +
      (1+lo r (n-r))*lin (free m r a G H) Y + remainder m r a G H Y := by
  rw [U,on_field p G H hy,linear_split p G H (mem_powersetCard.mp hy).1,center,remainder]
  ring

theorem rem_zero (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    avg (layer (r-1) (ground a)) (remainder m r a G H) = 0 := by
  have hr := p.hr
  have h := room p a
  have g : r-1 ≤ (ground a).card := by omega
  unfold remainder
  rw [avg_sub,avg_mul_left,restricted_lin _ g,plus_sum p a G H,mul_zero,mul_zero,sub_zero]
  exact (residue_van a (by omega) (extra_room p) _).mean (by omega)

theorem rem_square (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n) :
    dot (layer (r-1) (ground a)) (remainder m r a G H) (remainder m r a G H) ≤
      varianceCap m r a G H := by
  have hr := p.hr
  have y := vanish (by omega : 1 ≤ r-1)
    (residue_van a (by omega) (extra_room p) (scaled m r G H)) (plus m r a G H)
  let d := layer (r-1) (ground a)
  let v := lin (plus m r a G H)
  let u := residue r a (scaled m r G H)
  let c := lo r (n-r)
  have e : dot d (remainder m r a G H) (remainder m r a G H) =
      c^2*dot d v v + dot d u u := by
    change dot d (fun Y => u Y-c*v Y) (fun Y => u Y-c*v Y) = _
    have z : dot d u v = 0 := y
    rw [sub,scale,comm _ u (fun Y => _),sub,scale,comm _ v (fun Y => u Y-c*v Y),
      sub,scale,comm _ v u,z]
    ring
  exact e.trans_le (add_le_add (mul_le_mul_of_nonneg_left (plus_norm p o a)
    (sq_nonneg _)) (free_forms p a G H).1)

theorem field_mean (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    avg (layer (r-1) (ground a)) (U m r a G H) = center m r a G H := by
  have hr := p.hr
  have h := room p a
  have g : r-1 ≤ (ground a).card := by omega
  rw [avg_congr (fun _ hy => field p G H hy),avg_add,avg_add,rem_zero p,avg_mul_left,
    restricted_lin _ g,free_sum p,avg_const (powersetCard_nonempty.mpr g)]
  ring

#print axioms field
#print axioms rem_zero
#print axioms rem_square
#print axioms field_mean
end Erdos1020.Slice.Traces.Peak
