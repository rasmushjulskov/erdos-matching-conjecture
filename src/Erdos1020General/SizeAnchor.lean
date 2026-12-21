import Erdos1020General.SizeField

/-! Uniform bounds for marked coefficients, the count covariance and the lower projection. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

variable {C V : ℝ} {c : Fin n → ℝ}

theorem Frame.expected_marks (p : Frame m r M T) :
    mean r (number M) ≤ 1 := by
  have hr := p.hr
  have hm := p.hm
  have t : m*r ≤ n := by
    have := p.ground
    rw [Nat.succ_mul] at this
    omega
  have u : 0 < n := by have := p.within; omega
  rw [number_mean p.within.le,p.size,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast t

theorem Frame.mark_scale_le (p : Frame m r M T) : markScale n m r ≤ 1 := by
  have hr := p.hr
  have hn := p.within
  have w : 1 ≤ inflation n r := by
    have h : (r:ℝ) < n := by exact_mod_cast hn
    rw [inflation,le_div_iff₀ (sub_pos.mpr h)]
    linarith only [show (3:ℝ) ≤ r by exact_mod_cast hr]
  have z : 0 ≤ markScale n m r := mul_nonneg p.kap_pos.le (Nat.cast_nonneg _)
  have e : inflation n r*markScale n m r = mean r (number M) := by
    rw [markScale,← mul_assoc,inflate_kap (by omega) hn,number_mean hn.le,p.size]
    ring
  exact (le_mul_of_one_le_left z w).trans (e.le.trans p.expected_marks)

theorem Frame.anchor_le (p : Frame m r M T) (o : Pair (m+1) r G H) :
    |anchor r M H| ≤ 1 := by
  let f := nested (r-1) H
  have t : Probability r f := fun X _ => avg_range fun Y _ => o.range Y
  have e (X : Row n) : 0 ≤ number M X := Nat.cast_nonneg _
  have g : 0 ≤ mean r (number M) := Draw.nonneg_average _ (fun X _ => e X)
  have l : 0 ≤ ip r f (number M) :=
    Draw.nonneg_average _ fun X hX => mul_nonneg (t X hX).1 (e X)
  have a : ip r f (number M) ≤ mean r (number M) :=
    avg_mono fun X hx => mul_le_of_le_one_left (e X) (t X hx).2
  have u := mul_le_of_le_one_left g t.mean_range.2
  change |ip r f (number M)-mean r f*mean r (number M)| ≤ 1
  exact abs_le.mpr ⟨by linarith only [u,l,p.expected_marks],
    by linarith only [a,p.expected_marks,mul_nonneg t.mean_range.1 g]⟩

theorem Frame.lower_projection (p : Frame m r M T) (o : Pair (m+1) r G H) :
    |linearGram r (nested (r-1) H) (nested (r-1) H)| ≤ 1/4 := by
  have hr := p.hr
  have t : Probability r (nested (r-1) H) := fun X _ => avg_range fun Y _ => o.range Y
  obtain ⟨a,b⟩ := linear_size (by omega) p.within (nested (r-1) H)
  rw [abs_of_nonneg a]
  exact b.trans t.quarter

theorem Frame.mark_abs (p : Frame m r M T) (h : Limits r c C V) (j : ℕ) :
    |powMass (kap n r) M c j| ≤ C^j := by
  have v : |∑ i ∈ M, c i^j| ≤ ∑ _i ∈ M, C^j := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.pop.cap i (mem_univ _)) _
  rw [sum_const,nsmul_eq_mul,p.size] at v
  rw [powMass,abs_mul,abs_of_pos p.kap_pos]
  refine (mul_le_mul_of_nonneg_left v p.kap_pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg h.pop.radius _) p.mark_scale_le

theorem Frame.cut_abs (p : Frame m r M T) (h : Limits r c C V) {z : ℝ}
    (cut : Separates M T c z) : |z| ≤ C := by
  obtain ⟨i,hi⟩ := p.nonempty.1
  obtain ⟨j,hj⟩ := p.nonempty.2
  exact abs_le.mpr ⟨(abs_le.mp (h.pop.cap j (mem_univ _))).1.trans (cut.2 _ hj),
    (cut.1 _ hi).trans (abs_le.mp (h.pop.cap i (mem_univ _))).2⟩

#print axioms Frame.mark_scale_le
#print axioms Frame.anchor_le
#print axioms Frame.lower_projection
#print axioms Frame.mark_abs
#print axioms Frame.cut_abs
end Erdos1020.Slice.Traces
