import Erdos1020General.PeakRemainder

/-! Charge each bounded indicator against the same centered residual. The common half-norm error survives the convex combination. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {S : Row n} {a : Fin n} {f : Row n → ℝ} {D : Family n}

theorem half_norm (ne : D.Nonempty) (hf : ∀ X ∈ D, 0 ≤ f X ∧ f X ≤ 1) :
    Real.sqrt (dot D (fun X => f X-1/2) (fun X => f X-1/2)) ≤ 1/2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  apply le_trans _ (avg_const ne ((1/2:ℝ)^2)).le
  apply avg_mono
  intro X hx
  obtain ⟨u,v⟩ := hf X hx
  nlinarith only [mul_nonneg u (sub_nonneg.mpr v)]

theorem pair_floor (p : Frame m r M T) (o : OnLine (m+1) r G H) (a : Fin n)
    (hf : ∀ X ∈ layer (r-1) (ground a), 0 ≤ f X ∧ f X ≤ 1) :
    -noise m r a G H ≤ dot (layer (r-1) (ground a)) f (remainder m r a G H) := by
  have cap := room p a
  have ne : (layer (r-1) (ground a)).Nonempty :=
    powersetCard_nonempty.mpr (by omega)
  have e := (neg_cs (layer (r-1) (ground a)) (fun X => f X-1/2)
    (remainder m r a G H)).trans (mul_le_mul (half_norm ne hf)
      (Real.sqrt_le_sqrt (rem_square p o a)) (Real.sqrt_nonneg _) (by norm_num))
  rw [sub,show dot (layer (r-1) (ground a)) (fun _ => 1/2) (remainder m r a G H) = 0 by
    rw [dot,avg_mul_left,rem_zero p,mul_zero],sub_zero] at e
  exact neg_le.mp e

def onCov (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  dot (layer (r-1) (ground a)) (part a (ind G)) (lin (free m r a G H))

def offCov (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  dot (layer r (ground a)) (ind G) (lin (free m r a G H))

def offParent (r : ℕ) (a : Fin n) (G : Family n) :=
  parent r (ground a) (ind G)

theorem parent_range (p : Frame m r M T) (G : Family n) (a : Fin n) :
    ∀ Y ∈ layer (r-1) (ground a), 0 ≤ offParent r a G Y ∧ offParent r a G Y ≤ 1 := by
  intro Y hy
  rw [offParent,parent_eq (by have := p.hr; omega) (room p a).le hy]
  exact avg_range (fun _ _ => ind_range ..)

theorem parent_mean (p : Frame m r M T) (G : Family n) (a : Fin n) :
    avg (layer (r-1) (ground a)) (offParent r a G) = edgeOff r a G :=
  parent_avg (by have := p.hr; omega) (room p a).le (ind G)

theorem parent_corr (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (a : Fin n) :
    dot (layer (r-1) (ground a)) (offParent r a G) (lin (free m r a G H)) =
      Ordered.Sections.R r * offCov m r a G H := by
  rw [offParent,parent_dot (by have := p.hr; omega) (room p a).le,
    offCov,comm _ (ind G),← scale]
  apply dot_congr
  intro X hx
  have s := (mem_powersetCard.mp hx).2
  rw [nested,restricted_lin _ (by rw [s]; omega),s,Ordered.Sections.R]

#print axioms pair_floor
#print axioms parent_range
#print axioms parent_mean
#print axioms parent_corr
end Erdos1020.Slice.Traces.Peak
