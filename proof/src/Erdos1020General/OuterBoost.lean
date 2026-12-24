import Erdos1020General.OuterSignal

/-! Trade the upper test for a lower bound on the smaller slice variance. Testing on the larger slice first avoids a separate contraction estimate for the extension operator. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {g : Row n → ℝ} {a : Fin n → ℝ} {γ w : ℝ}

theorem variance_pos (hr : 1 ≤ r) (hn : r < n) (a : Fin n → ℝ) :
    0 ≤ variance r a := by
  have v := kap_pos_nat hr hn
  exact mul_nonneg v.le (sum_nonneg fun _ _ => sq_nonneg _)

theorem boost (h : Shape n m r) (hg : Probability r g) (zero : ∑ i, a i = 0)
    (pw : 0 < w) (lo : w ≤ mean r g) (p : 0 ≤ γ) (corr : γ*mean r g ≤ ip r g (lin a)) :
    R r*w*γ^2 ≤ (1-w)*variance (r-1) a := by
  have hr := h.hr
  have hn := h.room
  have u := pw.trans_le lo
  have q := Rpos h.hr
  have v : 0 ≤ variance (r-1) a := variance_pos (by omega) (by omega) a
  have z : mean r (lin a) = 0 := avg_lin (by rw [Fintype.card_fin]; omega) zero
  have c := ip_center (by omega) (lin a) g z
  have e : ip r (lin a) (lin a) = variance r a := by
    rw [variance_eq (by omega) (by omega) zero,ip,dot]
    simp only [mean,sq]
  have y : (γ*mean r g)^2 ≤ variance r a*(mean r g*(1-mean r g)) := by
    rw [ip,comm,← ip] at corr
    exact (pow_le_pow_left₀ (mul_nonneg p u.le) corr 2).trans
      (c.trans (mul_le_mul_of_nonneg_left hg.variance_bound (nonneg _ _)) |>.trans_eq
        (by rw [e]))
  have y' : mean r g*γ^2 ≤ variance r a*(1-mean r g) := by
    apply le_of_mul_le_mul_left _ u
    linarith only [y]
  have j := mul_le_mul_of_nonneg_left y' (sq_nonneg (R r))
  rw [← mul_assoc (R r^2) (variance r a),scale_variance h] at j
  apply le_of_mul_le_mul_left _ q
  have lower := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lo (sq_nonneg γ))
    (sq_nonneg (R r))
  have top := mul_le_mul_of_nonneg_right (mul_le_mul h.le_R (sub_le_sub_left lo 1)
    (sub_nonneg.mpr hg.mean_range.2) q.le) v
  linarith only [lower,j,top]

def parents (g : Row n → ℝ) (Y : Row n) := extend Y g

theorem parents_mean (hr : 1 ≤ r) (hn : r ≤ n) (g : Row n → ℝ) :
    mean (r-1) (parents g) = mean r g := by
  rw [← JointAvg.upper r g,couples hr hn]
  rfl

theorem parents_ip (hr : 1 ≤ r) (hn : r ≤ n) (g : Row n → ℝ) (a : Fin n → ℝ) :
    ip (r-1) (parents g) (lin a) = R r*ip r g (lin a) := by
  rw [ip,comm,← ip,show parents g = fun Y => extend Y g from rfl,← adj_extend hr hn,ip,ip,comm _ g _,← scale]
  refine avg_congr fun X hx => ?_
  have h := (mem_powersetCard.mp hx).2
  have z : r-1 ≤ X.card := by omega
  dsimp only
  rw [nested,restricted_lin _ z,h,Nat.cast_sub hr,Nat.cast_one,R]
  field_simp

theorem parents_range (hr : 1 ≤ r) (hg : Probability r g) :
    Probability (r-1) (parents g) := by
  intro Y hy
  refine avg_range fun I hi => hg _ ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hi
  refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
  rw [card_union_of_disjoint (subset_compl_iff_disjoint_left.mp sub),sz,(mem_powersetCard.mp hy).2]
  omega

#print axioms variance_pos
#print axioms boost
#print axioms parents_mean
#print axioms parents_ip
#print axioms parents_range
end Erdos1020.Slice.Traces.Outer
