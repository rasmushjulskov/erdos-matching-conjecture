import Erdos1020General.DrawYoung

/-! Even majorants, adjacent odd orders and arbitrary monomials through degree eight. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s r d : ℕ} {S : Row n} {c : Fin n → ℝ}

variable {C W : ℝ} {M : ℕ → ℝ} {α : Type*}

theorem cauchy (T : Finset α) (f g : α → ℝ) :
    (avg T (fun i => f i*g i))^2 ≤ avg T (fun i => f i^2)*avg T (fun i => g i^2) := by
  simp only [avg,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq T f g) (sq_nonneg _)

theorem nonneg_average (T : Finset α) {f : α → ℝ} (hf : ∀ i ∈ T, 0 ≤ f i) :
    0 ≤ avg T f := div_nonneg (sum_nonneg hf) (by positivity)

structure Table (C W : ℝ) (M : ℕ → ℝ) where
  A : ℕ → ℝ
  B : ℕ → ℝ
  first_rows : Recurrence (first C W) A 8
  second_rows : Recurrence (second C W) B 4
  nn : ∀ j ≤ 8, 0 ≤ M j
  even : ∀ j ≤ 4, A (2*j) ≤ M (2*j) ∧ B j ≤ M (2*j)
  odd : ∀ j < 4, M (2*j) * M (2*(j+1)) ≤ M (2*j+1)^2

theorem Table.interpolate (h : Table C W M) (T : Finset α) (f : α → ℝ)
    (even : ∀ j ≤ 4, avg T (fun i => (f i)^(2*j)) ≤ M (2*j))
    (hd : d ≤ 8) : avg T (fun i => (f i)^d) ≤ M d := by
  let j := d/2
  have t : j ≤ 4 := by unfold j; omega
  by_cases e : d = 2*j
  · rw [e]; exact even j t
  have u : d = 2*j+1 := by unfold j at *; omega
  have v : j < 4 := by omega
  have k := cauchy T (fun i => (f i)^j) (fun i => (f i)^(j+1))
  have a (i) (l : ℕ) : ((f i)^l)^2 = (f i)^(2*l) := by rw [← pow_mul,mul_comm]
  have b (i) : (f i)^j*(f i)^(j+1) = (f i)^d := by rw [← pow_add]; congr 1; omega
  simp only [a,b] at k
  have z : 0 ≤ avg T (fun i => (f i)^(2*(j+1))) :=
    nonneg_average _ fun i _ => by rw [← a]; exact sq_nonneg _
  apply le_of_sq_le_sq _ (h.nn d hd)
  refine k.trans ((mul_le_mul (even j t) (even (j+1) v) z (h.nn _ (by omega))).trans ?_)
  rw [u]
  exact h.odd _ v

theorem Table.lin_bound (h : Table C W M) (p : Population S c r C W)
    (hs : s ≤ r) (ht : s ≤ S.card) (hd : d ≤ 8) :
    avg (layer s S) (fun X => |lin c X|^d) ≤ M d := by
  refine h.interpolate _ (fun X => |lin c X|) (fun j hj => ?_) hd
  simp only [pow_mul,sq_abs]
  have a := (p.lin_even h.first_rows hs ht hj).trans (h.even j hj).1
  simpa only [pow_mul] using a

theorem Table.size_bound (h : Table C W M) (p : Population S c r C W)
    (hs : s ≤ r) (ht : s ≤ S.card) (hd : d ≤ 8) :
    avg (layer s S) (fun X => size c X^d) ≤ M d := by
  refine h.interpolate _ (size c) (fun j hj => ?_) hd
  simp only [pow_mul,size_sq]
  exact (p.power_two h.second_rows hs ht hj).trans (h.even j hj).2

open Sampling

theorem Table.local_bound (h : Table C W M) (p : Population S c r C W)
    (hs : s ≤ r) (ht : s ≤ S.card) (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j) (hd : l.sum ≤ 8) :
    avg (layer s S) (fun X => |monomial c l X|) ≤ M l.sum := by
  obtain ⟨a,b,e,t⟩ := split_local (n := n) l hl
  refine (avg_mono (A := layer s S) fun X _ => t c X).trans ?_
  rw [← e] at hd ⊢
  by_cases z : a+b = 0
  · have u : a = 0 := by omega
    have v : b = 0 := by omega
    simpa [u,v] using h.lin_bound p hs ht hd
  have q : 0 < (a:ℝ)+b := by exact_mod_cast (show 0 < a+b by omega)
  apply le_of_mul_le_mul_left _ q
  rw [← avg_mul_left,add_mul]
  refine (avg_mono fun X _ => weighted (abs_nonneg (lin c X)) (size_nn c X) a b).trans ?_
  rw [avg_add,avg_mul_left,avg_mul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.lin_bound p hs ht hd) (by positivity))
    (mul_le_mul_of_nonneg_left (h.size_bound p hs ht hd) (by positivity))

theorem Table.local_square (h : Table C W M) (p : Population S c r C W)
    (hs : s ≤ r) (ht : s ≤ S.card) (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j) (hd : l.sum ≤ 4) :
    avg (layer s S) (fun X => monomial c l X^2) ≤ M (2*l.sum) := by
  have t := h.local_bound p hs ht (l++l)
    (by simpa only [List.mem_append,or_self] using hl)
    (by rw [List.sum_append]; omega)
  have e (X : Row n) : |monomial c (l++l) X| = monomial c l X^2 := by
    simp only [monomial,List.map_append,List.prod_append,← sq]
    exact abs_of_nonneg (sq_nonneg _)
  simpa only [e,List.sum_append,two_mul] using t

#print axioms cauchy
#print axioms Table.interpolate
#print axioms Table.local_bound
#print axioms Table.local_square
end Erdos1020.Slice.Traces.Draw
