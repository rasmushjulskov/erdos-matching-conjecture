import Erdos1020General.PeakSection

/-! Recenter the global labels on the free ground set. The offsets on the two layers are exact. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n} {Y : Row n}

def free (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (i : Fin n) :=
  label m r G H i + shift m r G H a / ((n:ℝ)-r)

theorem shift_price (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    inflation n r * shift m r G H a = label m r G H a :=
  mul_div_cancel₀ _ (inflation_pos (by have := p.hr; omega) p.within).ne'

theorem free_sum (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    lin (free m r a G H) (ground a) = 0 := by
  have hr := p.hr
  have hn := p.within
  have v := label_zero m r G H
  rw [← add_sum_erase _ _ (mem_univ a)] at v
  have z : ∑ i ∈ ground a, label m r G H i = -label m r G H a :=
    eq_neg_of_add_eq_zero_right v
  have q : (r:ℝ) < n := by exact_mod_cast hn
  have h := sub_pos.mpr q
  unfold lin free
  rw [sum_add_distrib,z,sum_const,nsmul_eq_mul,← shift_price p,ground,card_erase_of_mem
    (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,inflation]
  field_simp
  ring

theorem on_linear (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
    (h : Y ∈ layer (r-1) (ground a)) :
    part a (linear m r G H) Y = shift m r G H a + lin (free m r a G H) Y := by
  have hr := p.hr
  have off : a ∉ Y := fun b => notMem_erase _ _ ((mem_powersetCard.mp h).1 b)
  have q : (r:ℝ) < n := by exact_mod_cast p.within
  have e := sub_pos.mpr q
  unfold part linear lin free
  rw [sum_insert off,sum_add_distrib,sum_const,nsmul_eq_mul,(mem_powersetCard.mp h).2,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,← shift_price p,inflation]
  field_simp
  ring

theorem off_linear (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
    (h : X ∈ layer r (ground a)) :
    linear m r G H X = lin (free m r a G H) X - rate n r * shift m r G H a := by
  have q : (r:ℝ) < n := by exact_mod_cast p.within
  have e := sub_pos.mpr q
  unfold linear lin free
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,(mem_powersetCard.mp h).2,rate,Nat.cast_sub p.within.le]
  ring

theorem minus_sum (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    lin (minus m r a G H) (ground a) = 0 :=
  coord_sum (by have := p.hr; omega) (room p a).le _

theorem plus_sum (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    lin (plus m r a G H) (ground a) = 0 :=
  coord_sum (by have := p.hr; omega) ((Nat.sub_le ..).trans (room p a).le) _

theorem link_expand (p : Frame m r M T) (a i : Fin n) (hi : i ∈ ground a)
    (f : Row n → ℝ) :
    Traces.link r f univ i =
      ((r-1:ℕ):ℝ)/(ground a).card * Traces.link (r-1) (part a f) (ground a) i +
      (1-((r-1:ℕ):ℝ)/(ground a).card) * Traces.link r f (ground a) i := by
  have hr := p.hr
  have ia : i ≠ a := (mem_erase.mp hi).1
  have u := condition (mem_erase.mpr ⟨ia.symm, mem_univ a⟩)
    (by omega : 1 ≤ r-1) (fun X => f (insert i X))
  unfold Traces.link at u ⊢
  rw [u,erase_right_comm,card_erase_of_mem (mem_univ i),ground,
    card_erase_of_mem (mem_univ a)]
  simp only [part,insert_comm i a]

#print axioms free_sum
#print axioms on_linear
#print axioms off_linear
#print axioms link_expand
end Erdos1020.Slice.Traces.Peak
