import Erdos1020General.DrawSwap

/-! A sum on a uniform subset is convexly dominated by the sum of
independent uniform draws. No asymptotic approximation is needed. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s : ℕ} {S : Row n} {c : Fin n → ℝ} {φ : ℝ → ℝ} {pos : Prop}

def independent (S : Row n) (c : Fin n → ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | k+1, f => avg S (fun i => independent S c k (fun x => f (c i+x)))

theorem fresh (hs : 1 ≤ s) (ht : s ≤ S.card) (c : Fin n → ℝ) (φ : ℝ → ℝ) :
    avg (layer (s-1) S) (fun Y => ∑ i ∈ S \ Y, φ (c i+lin c Y)) =
      ((S.card-(s-1):ℕ):ℝ)*avg (layer s S) (fun X => φ (lin c X)) := by
  have e : avg (layer s S) (fun X => φ (lin c X)) =
      avg (layer (s-1) S) (fun Y => avg (S \ Y) (fun j => φ (lin c (insert j Y)))) := by
    rw [← inside_pair hs ht (fun X _ => φ (lin c X))]
    refine avg_congr fun X hx => ?_
    have v := powersetCard_nonempty.mpr (show s-1 ≤ X.card by
      rw [(mem_powersetCard.mp hx).2]; omega)
    rw [avg_const v]
  rw [e,← avg_mul_left]
  refine avg_congr fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  rw [← sz,← card_sdiff_of_subset sub,← K5M2.sum_eq_card_mul_avg]
  refine sum_congr rfl fun i hi => ?_
  simp only [lin,sum_insert (mem_sdiff.mp hi).2]

theorem replace_one (hs : 1 ≤ s) (ht : s ≤ S.card)
    (h : Mid pos φ) (hc : pos → ∀ i ∈ S, 0 ≤ c i) :
    avg (layer s S) (fun X => φ (lin c X)) ≤
      avg S (fun i => avg (layer (s-1) S) (fun Y => φ (c i+lin c Y))) := by
  rw [avg_swap]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by exact_mod_cast (show 0 < S.card by omega))
  have a : ((S.card:ℝ)*avg (layer (s-1) S) (fun Y => avg S (fun i => φ (c i+lin c Y)))) =
      avg (layer (s-1) S) (fun Y => ∑ i ∈ S \ Y, φ (c i+lin c Y)) +
      avg (layer (s-1) S) (fun Y => ∑ i ∈ Y, φ (c i+lin c Y)) := by
    rw [← avg_mul_left,← avg_add]
    refine avg_congr fun Y hy => ?_
    rw [← K5M2.sum_eq_card_mul_avg,sum_sdiff (mem_powersetCard.mp hy).1]
  rw [a,fresh hs ht,Nat.cast_sub (show s-1 ≤ S.card by omega)]
  linarith only [duplicate_mean hs ht h hc]

theorem compare (ht : s ≤ S.card) (h : Mid pos φ) (hc : pos → ∀ i ∈ S, 0 ≤ c i) :
    avg (layer s S) (fun X => φ (lin c X)) ≤ independent S c s φ := by
  induction s generalizing φ with
  | zero => simp [layer,lin,avg,independent]
  | succ k ih =>
    rw [independent]
    refine (replace_one (by omega) ht h hc).trans (avg_mono fun i hi => ?_)
    exact ih (by omega) (h.shift (fun p => hc p i hi))

theorem even_mid (d : ℕ) (hd : d ≤ 4) : Mid False (fun x => x^(2*d)) := by
  intro x t _
  have p := sq_nonneg t
  have q := sq_nonneg (t^2)
  have a := sq_nonneg (t^3)
  have b := sq_nonneg (t^4)
  have g := sq_nonneg (t*x)
  have e := sq_nonneg (t^2*x)
  have f := sq_nonneg (t*x^2)
  have u := sq_nonneg (t^3*x)
  have v := sq_nonneg (t*x^3)
  have w := sq_nonneg (t^2*x^2)
  interval_cases d <;> norm_num <;> linarith only [p,q,a,b,g,e,f,u,v,w]

theorem small_mid (d : ℕ) (hd : d ≤ 4) : Mid True (fun x => x^d) := by
  intro x t h
  have p := sq_nonneg t
  have q := sq_nonneg (t^2)
  have a := sq_nonneg (t*x)
  have u := mul_nonneg (h trivial) p
  interval_cases d <;> norm_num <;> linarith only [p,q,a,u]

theorem centered_compare (ht : s ≤ S.card) (c : Fin n → ℝ) (d : ℕ) (hd : d ≤ 4) :
    avg (layer s S) (fun X => (lin c X)^(2*d)) ≤ independent S c s (fun x => x^(2*d)) :=
  compare ht (even_mid d hd) False.elim

theorem square_compare (ht : s ≤ S.card) (c : Fin n → ℝ) (d : ℕ) (hd : d ≤ 4) :
    avg (layer s S) (fun X => (power c 2 X)^d) ≤
      independent S (fun i => c i^2) s (fun x => x^d) :=
  compare ht (small_mid d hd) (fun _ _ _ => sq_nonneg _)

#print axioms fresh
#print axioms compare
#print axioms centered_compare
#print axioms square_compare
end Erdos1020.Slice.Traces.Draw
