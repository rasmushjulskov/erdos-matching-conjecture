import Erdos1020General.RankRun

/-! Combine closed intervals on the two axes and check the floor and the cap of each rank range. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Ordered.Sections
variable {i j : ℕ} {g : Gauge ℝ}

variable {d : Gauge Wire} {v u l w : Wire} {xs : List Cell}

def validated (d : Gauge Wire) (v u l w : Wire) (xs : List Cell) :=
  (l <ₒ w).code && rowRun d v u l w xs

theorem row_ok (h : validated d v u l w xs = true) :
    Strip d.read v.value u.value l.value w.value := by
  rw [validated,Bool.and_eq_true] at h
  exact strip h.2 ((strict _ _).sound h.1)

theorem Strip.horiz {a b c x y : ℝ} (p : Strip g x y a b) (q : Strip g x y b c) :
    Strip g x y a c := by
  intro i n m r M T G H h s v u t z
  rcases le_total (excess r G H-eMin (m+1) r) b with j|j
  · exact p h s v u t j
  · exact q h s v u j z

theorem Strip.vert {a b c x y : ℝ} (p : Strip g a b x y) (q : Strip g b c x y) :
    Strip g a c x y := by
  intro i n m r M T G H h s v u t z
  rcases le_total (energy m r G H) b with j|j
  · exact p h s v j t z
  · exact q h s j u t z

def Closed (i j : ℕ) : Prop :=
  ∀ {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ},
    Scene m r M T G H → Cuts i j r → ∃ z, Defeat z m r G H

open scoped Arithmetic in
def testBand (i j : ℕ) (d : Gauge Wire) (v u : Wire) : Bool :=
  (axisTest i j d).code && ((17/20*(sqr (1-(1-d.U)*d.E)/d.R)) ≤ₒ u).code &&
    (if 24 ≤ i then (v ≤ₒ 1/16).code else (v ≤ₒ 0).code)

theorem band_ok (hi : 3 ≤ i) (h : testBand i j d v u = true)
    (s : Strip d.read v.value u.value 0 (1/10)) : Closed i j := by
  intro n m r M T G H q t
  rw [testBand,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  have p := in_band hi q.hm t a
  refine s q p ?_ ?_ (sub_nonneg.mpr q.e) (by linarith only [q.small])
  · split_ifs at c with k
    · have f : floorV (m+1) r = 1/16 := by
        have := q.hm; have := t.1
        unfold floorV
        rw [if_pos (by constructor <;> omega)]
      have k₁ : v.value ≤ 1/16 := (weak _ _).sound c
      exact k₁.trans (f.ge.trans q.lo)
    · have := q.f.hr
      exact le_trans ((weak _ _).sound c) (energy_nonneg (by omega) q.f.within m G H)
  · have x := sub_nonneg.mpr (q.e.trans q.excess_range.2)
    have y := fraction (pow_le_pow_left₀ x p.one_ratio 2) (sq_nonneg _) p.e.rp p.lower
    apply (star_max q).trans
    apply (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 17/20)).trans
    exact (weak _ _).sound b

end Test

#print axioms Test.row_ok
#print axioms Test.Strip.horiz
#print axioms Test.Strip.vert
#print axioms Test.band_ok
end Erdos1020.Slice.Traces.Low
