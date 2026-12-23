import Erdos1020General.PeakOrthogonal
import Erdos1020General.PeakMultiplier
import Erdos1020General.SectionCenters

/-! Omitting one label. The free projection loses at most the reciprocal off-probability in the squared norm of the residual. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {S : Row n} {a : Fin n} {t : ℕ} {u : Fin n → ℝ} {f : Row n → ℝ}

theorem layer_split (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n) (f : Row n → ℝ) :
    avg (layer r (ground a)) f = mean r f +
      rate n r * (mean r f - avg (layer (r-1) (ground a)) (part a f)) := by
  have e := avg_insert (ground a) a (notMem_erase _ _) r hr f
  have size : ((ground a).card:ℝ)+1 = n := by
    exact_mod_cast (by rw [ground, card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]; omega : (ground a).card+1 = n)
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have large : (r:ℝ) < n := by exact_mod_cast (by omega : r < n)
  have nn := sub_pos.mpr large
  rw [size,show insert a (ground a) = univ from insert_erase (mem_univ _)] at e
  rw [mean,space,e,rate,Nat.cast_sub (by omega : r ≤ n)]
  unfold part
  field_simp
  ring

theorem layer_cost (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n) (f : Row n → ℝ) :
    dot (layer r (ground a)) f f ≤ (1+rate n r)*ip r f f := by
  have h := layer_split a hr room (fun X => f X * f X)
  have q : 0 ≤ rate n r := by unfold rate; positivity
  have p := mul_nonneg q (EMC.Spec.nonneg (layer (r-1) (ground a)) (part a f))
  change _ ≤ (1+rate n r)*mean r (fun X => f X*f X)
  unfold dot
  rw [h]
  unfold dot part at p
  unfold part
  linarith

theorem free_cost (a : Fin n) (hr : 1 ≤ r) (room : 2*r < n) (f : Row n → ℝ) :
    let S := ground a
    dot (layer r S) (diff r S f) (diff r S f) ≤
      (1+rate n r) * ip r (diff r univ f) (diff r univ f) := by
  have sz : r < (ground a).card := by simp [ground]; omega
  have h := layer_cost a hr room.le (diff r univ f)
  dsimp only
  apply le_trans _ h
  let c := coord r univ f
  let b := lin c (ground a) / (ground a).card
  let u := fun i => c i - b
  have hb : (0:ℝ) < (ground a).card := by exact_mod_cast (by omega : 0 < (ground a).card)
  have z : lin u (ground a) = 0 := by
    simp only [u,lin,sum_sub_distrib,sum_const,nsmul_eq_mul,b]
    rw [mul_div_cancel₀ _ hb.ne',sub_self]
  apply le_trans (diff_best hr sz f z (mean r f+(r:ℝ)*b))
  unfold dot
  refine le_of_eq (avg_congr fun X hx => ?_)
  have l : lin u X = lin c X - (r:ℝ)*b := by
    simp only [u,lin,sum_sub_distrib,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hx).2]
  rw [l]
  change _ = (f X-mean r f-lin c X)*(f X-mean r f-lin c X)
  ring

def offRest (r : ℕ) (a : Fin n) (f : Row n → ℝ) (X : Row n) :=
  -(rate n r)⁻¹ * diff r (ground a) f X

def residue (r : ℕ) (a : Fin n) (f : Row n → ℝ) :=
  K r (ground a) (offRest r a f)

theorem off_van (a : Fin n) (hr : 1 ≤ r) (room : 2*r < n) (f : Row n → ℝ) :
    Van (ground a) r 2 (offRest r a f) := by
  have sz : r < (ground a).card := by simp [ground]; omega
  intro B hB hc
  unfold offRest
  rw [scale,van_diff hr sz f B hB hc,mul_zero]

theorem residue_van (a : Fin n) (hr : 1 ≤ r) (room : 2*r < n) (f : Row n → ℝ) :
    Van (ground a) (r-1) 2 (residue r a f) :=
  (off_van a hr room f).applyK (by simp [ground]; omega)

#print axioms layer_split
#print axioms free_cost
#print axioms off_van
#print axioms residue_van
end Erdos1020.Slice.Traces.Peak
