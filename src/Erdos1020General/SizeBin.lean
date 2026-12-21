import Erdos1020General.SizeAnchor

/-! Both lower and upper conditioning costs are at most four, even for two marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

variable {c : Fin n → ℝ} {C V : ℝ} {s d : ℕ}

theorem Frame.chance_lower (p : Frame m r M T) (hs : s = r ∨ s = r-1) (hd : d ≤ 1) :
    1/4 ≤ chance s M.card T.card d := by
  have hr := p.hr
  have hm := p.hm
  have e : 1/3 ≤ lowerFail (m+1) r := lower_third (by omega) (by omega)
  have f : 4/5 ≤ retention m r := by
    have a : (2:ℝ) ≤ m := by exact_mod_cast hm
    have b : (3:ℝ) ≤ r := by exact_mod_cast hr
    have u : 4 ≤ (m:ℝ)*(r-1) := by
      linarith only [mul_le_mul a (by linarith : (2:ℝ) ≤ r-1) (by norm_num) (by positivity)]
    rw [retention,le_div_iff₀ (by linarith only [u])]
    linarith only [u]
  rcases hs with rfl | rfl <;> interval_cases d
  · rw [chance_zero,p.old.1]
    exact weight_quarter (by omega) (by omega)
  · rw [p.singles.1]; linarith only [e]
  · rw [chance_zero,p.old.2]; linarith only [e]
  rw [p.singles.2]
  linarith only [mul_le_mul f e (by norm_num) (by linarith only [f])]

theorem Frame.zone_abs (p : Frame m r M T) (hs : s = r ∨ s = r-1)
    (hd : d ≤ 1) (X : Row n) : |zoneWeight s M T (.fixed d) X| ≤ 4 := by
  have q := p.chance_lower hs hd
  rw [abs_of_nonneg (zone_nn _ _ _ _ _),zoneWeight,mask]
  split
  · rw [mul_one,inv_eq_one_div,div_le_iff₀ (by linarith only [q])]
    linarith only [q]
  norm_num

/-- On a one-mark row the marked linear sum is the coefficient of
that mark. It vanishes on a row with no marks. -/
def markValue (M : Row n) (c : Fin n → ℝ) (X : Row n) := lin c (M ∩ X)

theorem mark_insert {i : Fin n} {Y : Row n} (hi : i ∈ M) (off : Disjoint M Y)
    (c : Fin n → ℝ) : markValue M c (insert i Y) = c i := by
  have e : M ∩ insert i Y = {i} := by
    ext j
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.2.resolve_right (disjoint_left.mp off h.1),fun h => ⟨h.symm ▸ hi,Or.inl h⟩⟩
  simp [markValue,e,lin]

theorem Frame.zone_power (p : Frame m r M T) (hs : s = r ∨ s = r-1)
    (hd : d ≤ 1) (h : Limits r c C V) (X : Row n) (j : ℕ) :
    |zoneWeight s M T (.fixed d) X * markValue M c X ^ j| ≤ 4*C^j := by
  have u := h.pop.radius
  by_cases a : countMark M X = d
  · have t : |markValue M c X| ≤ C := by
      have q : |markValue M c X| ≤ ∑ _i ∈ M ∩ X, C :=
        (abs_sum_le_sum_abs c (M ∩ X)).trans (sum_le_sum fun i _ => h.pop.cap i (mem_univ _))
      rw [sum_const,nsmul_eq_mul,← countMark,a] at q
      exact q.trans (mul_le_of_le_one_left u (by exact_mod_cast hd))
    rw [abs_mul,abs_pow]
    exact mul_le_mul (p.zone_abs hs hd X) (pow_le_pow_left₀ (abs_nonneg _) t _)
      (by positivity) (by norm_num)
  simp only [zoneWeight,mask,ite_eq_right a,mul_zero,zero_mul,abs_zero]
  positivity

#print axioms Frame.chance_lower
#print axioms Frame.zone_abs
#print axioms mark_insert
#print axioms Frame.zone_power
end Erdos1020.Slice.Traces
