import Erdos1020General.PeakModes
import Erdos1020General.MarkOrdered
import Erdos1020General.MarkLinear

/-! Coordinates of a first projection on an arbitrary subset of the labels. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {S : Row n} {t : ℕ} {u : Fin n → ℝ} {a : Fin n}

def coord (t : ℕ) (S : Row n) (f : Row n → ℝ) (i : Fin n) :=
  inflation S.card t * (Traces.link t f S i-avg (layer t S) f)

def diff (t : ℕ) (S : Row n) (f : Row n → ℝ) (X : Row n) :=
  f X - avg (layer t S) f - lin (coord t S f) X

theorem coord_sum (ht : 1 ≤ t) (h : t ≤ S.card) (f : Row n → ℝ) :
    lin (coord t S f) S = 0 := by
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  have e := sum_links ht (ht.trans h) f (fun _ => 1)
  have a : avg (layer t S) (fun X => f X * lin (fun _ => 1) X) =
      avg (layer t S) f * t := by
    rw [← avg_mul_right]
    exact avg_congr fun X hx => by simp [lin,(mem_powersetCard.mp hx).2]
  rw [a] at e
  simp only [one_mul] at e
  unfold lin coord
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,e]
  field_simp
  ring

theorem link_coord (ht : 1 ≤ t) (h : t < S.card) (ha : a ∈ S) (z : lin u S = 0) :
    Traces.link t (lin u) S a = ((S.card:ℝ)-t)/(S.card-1:ℝ) * u a := by
  have er : lin u (S.erase a) = -u a := by
    unfold lin at *
    rw [← add_sum_erase _ _ ha] at z
    linarith
  have hs : t-1 ≤ (S.erase a).card := by rw [card_erase_of_mem ha]; omega
  have l (X) (hx : X ∈ layer (t-1) (S.erase a)) :
      lin u (insert a X) = u a + lin u X :=
    sum_insert (fun e => notMem_erase _ _ ((mem_powersetCard.mp hx).1 e))
  rw [Traces.link,avg_congr l,avg_add,avg_const (powersetCard_nonempty.mpr hs),
    restricted_lin u hs,er,card_erase_of_mem ha,Nat.cast_sub (ht.trans h.le),Nat.cast_one,
    Nat.cast_sub ht,Nat.cast_one]
  have p : (1:ℝ) < S.card := by exact_mod_cast (by omega : 1 < S.card)
  have a0 : (S.card:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem link_diff (ht : 1 ≤ t) (h : t < S.card) (ha : a ∈ S) (f : Row n → ℝ) :
    Traces.link t (diff t S f) S a = 0 := by
  have hs : t-1 ≤ (S.erase a).card := by rw [card_erase_of_mem ha]; omega
  have w := link_coord ht h ha (coord_sum ht h.le f)
  unfold Traces.link diff at *
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr hs),w]
  have p : (1:ℝ) < S.card := by exact_mod_cast (by omega : 1 < S.card)
  have pt : (t:ℝ) < S.card := by exact_mod_cast h
  have a0 : (S.card:ℝ)-1 ≠ 0 := by linarith
  have at0 : (S.card:ℝ)-t ≠ 0 := by linarith
  unfold coord inflation Traces.link
  field_simp
  ring

theorem van_diff (ht : 1 ≤ t) (h : t < S.card) (f : Row n → ℝ) :
    Van S t 2 (diff t S f) := by
  intro B hB hc
  by_cases b : B.card = 0
  · rw [card_eq_zero.mp b]
    simp only [dot,inc,empty_subset,↓reduceIte,mul_one,diff,avg_sub,
      avg_const (powersetCard_nonempty.mpr h.le),restricted_lin _ h.le,
      coord_sum ht h.le,sub_self,mul_zero]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : B.card = 1)
  have hi := singleton_subset_iff.mp hB
  have e := site_avg hi ht (diff t S f)
  rw [link_diff ht h hi,mul_zero] at e
  simpa only [dot,inc,singleton_subset_iff,atLabel] using e

#print axioms coord_sum
#print axioms link_coord
#print axioms link_diff
#print axioms van_diff
end Erdos1020.Slice.Traces.Peak
