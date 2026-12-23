import Erdos1020General.CertOrder

/-! A factor with more columns than rows, such as a sum of three square
factors, has a square factor with the same Gram matrix. -/

open Finset
namespace Erdos1020.RankThree
open Slice.Certificate

/-- Remove the first row by one orthogonal projection, then repeat. -/
theorem square {K : Type*} [Fintype K] : ∀ {d : ℕ} (A : Fin d → K → ℝ),
    ∃ R : Fin d → Fin d → ℝ, ∀ i j, gram R i j = gram A i j
  | 0,_ => ⟨fun i => i.elim0,fun i => i.elim0⟩
  | d+1,A => by
    set n := gram A 0 0 with hn
    have n0 : 0 ≤ n := sum_nonneg fun t _ => mul_self_nonneg _
    let c (i : Fin (d+1)) := gram A i 0 / Real.sqrt n
    obtain ⟨R,h⟩ := square fun (i : Fin d) t => A i.succ t - gram A i.succ 0 / n * A 0 t
    refine ⟨fun i => Fin.cons (c i) (Fin.cases (fun _ => 0) (fun k => R k) i),?_⟩
    have zero (e : n = 0) (i : Fin (d+1)) : gram A i 0 = 0 := by
      refine sum_eq_zero fun t _ => ?_
      have := (sum_eq_zero_iff_of_nonneg fun t _ => mul_self_nonneg (A 0 t)).mp e t (mem_univ _)
      rw [mul_self_eq_zero.mp this,mul_zero]
    have cc (i j : Fin (d+1)) : c i * c j = gram A i 0 * gram A j 0 / n := by
      simp only [c]; rw [div_mul_div_comm,Real.mul_self_sqrt n0]
    have res (i j : Fin d) : gram R i j = gram A i.succ j.succ -
        gram A i.succ 0 * gram A j.succ 0 / n := by
      have q : gram R i j = gram A i.succ j.succ - gram A j.succ 0 / n * gram A i.succ 0 -
          gram A i.succ 0 / n * gram A j.succ 0 +
          gram A i.succ 0 / n * (gram A j.succ 0 / n) * n := by
        rw [h,hn]
        simp only [gram,mul_sum,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun t _ => by ring
      rw [q]
      rcases eq_or_ne n 0 with e | e
      · simp [zero e]
      · field_simp; ring
    have first (i : Fin (d+1)) : c i * c 0 = gram A i 0 := by
      rw [cc,← hn]
      rcases eq_or_ne n 0 with e | e
      · simp [zero e]
      · field_simp
    have split (i j : Fin (d+1)) (u v : Fin d → ℝ) :
        ∑ t : Fin (d+1), (Fin.cons (c i) u : Fin (d+1) → ℝ) t *
          (Fin.cons (c j) v : Fin (d+1) → ℝ) t = c i * c j + ∑ t, u t * v t := by
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ]
    intro i j
    refine Eq.trans (split i j _ _) ?_
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [first]
    · simp [mul_comm (c 0),first,gram_symm A 0]
    · simp [first]
    · have := res i j
      simp only [Fin.cases_succ]
      rw [cc]
      change _ + gram R i j = _
      rw [this]; ring

theorem represents {d o : ℕ} {K : Type*} [Fintype K] {w : ℕ → ℝ} (A : Fin d → K → ℝ)
    (h : ∀ i j : Fin d, j ≤ i → w (o+(tri i.val+j.val)) = triangular A i j) :
    ∃ R, Represents w o d R := by
  obtain ⟨R,e⟩ := square A
  refine ⟨R,fun i j l => ?_⟩
  rw [matrix.lower _ _ _ _ _ l,h i j l]
  simp only [triangular,e]

theorem represents_zero {d o : ℕ} {w : ℕ → ℝ} (h : ∀ i < tri d, w (o+i) = 0) :
    ∃ R, Represents w o d R := by
  refine represents (K := Fin 0) (fun _ => Fin.elim0) fun i j l => ?_
  have a : tri i.val+j.val < tri d := by
    have s := tri_step i.val
    have m : tri (i.val+1) ≤ tri d := Nat.div_le_div_right (Nat.mul_le_mul i.isLt (by omega))
    have : j.val ≤ i.val := l
    omega
  rw [h _ a]
  simp [triangular,gram]

#print axioms square
#print axioms represents
#print axioms represents_zero
end Erdos1020.RankThree
