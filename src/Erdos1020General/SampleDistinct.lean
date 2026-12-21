import Erdos1020General.BaseFields

/-! Sums over ordered distinct labels. Including a prescribed subset
costs one falling-factorial probability, even when the sample is too
small and the probability vanishes. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Sampling
variable {n s : ℕ} {S A X : Row n} {i j : Fin n}

def distinct (c : Fin n → ℝ) : List ℕ → Row n → ℝ
  | [], _ => 1
  | d :: p, V => ∑ i ∈ V, c i^d * distinct c p (V.erase i)

theorem swap (c : Fin n → ℝ) (a b : ℕ) (p : List ℕ) (S : Row n) :
    distinct c (a :: b :: p) S = distinct c (b :: a :: p) S := by
  simp only [distinct,mul_sum]
  have h (i j) : i ∈ S ∧ j ∈ S.erase i ↔ j ∈ S ∧ i ∈ S.erase j := by
    simp only [mem_erase]
    constructor <;> rintro ⟨u,v,w⟩ <;> exact ⟨w,Ne.symm v,u⟩
  rw [sum_comm' (t' := S) (s' := fun j => S.erase j) (fun i j => (h i j).trans and_comm)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [erase_right_comm,mul_left_comm]

def prescribed (c : Fin n → ℝ) (p : List ℕ) (A X : Row n) :=
  if A ⊆ X then distinct c p (X \ A) else 0

theorem prescribe (sub : X ⊆ S) (c : Fin n → ℝ) (p : List ℕ) (A : Row n) (d : ℕ) :
    prescribed c (d :: p) A X =
      ∑ i ∈ S \ A, c i^d * prescribed c p (insert i A) X := by
  by_cases a : A ⊆ X
  · rw [prescribed,ite_eq_left a,distinct]
    simp only [prescribed,insert_subset_iff,a,and_true,mul_ite,mul_zero,← sum_filter]
    have h : (S \ A).filter (· ∈ X) = X \ A := by
      ext i
      simp only [mem_filter,mem_sdiff]
      exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨sub z.1,z.2⟩,z.1⟩⟩
    rw [h]
    refine sum_congr rfl fun i _ => ?_
    have e : (X \ A).erase i = X \ insert i A := by
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase,not_or]
      tauto
    rw [e]
  simp [prescribed,insert_subset_iff,a]

theorem specified_mean (hs : s ≤ S.card) (c : Fin n → ℝ) (p : List ℕ) (sub : A ⊆ S) :
    avg (layer s S) (prescribed c p A) =
      inclusionProb S.card s (A.card+p.length) * distinct c p (S \ A) := by
  induction p generalizing A with
  | nil =>
    unfold prescribed
    simpa [distinct,inclusionProb] using avg_subset s sub hs
  | cons d p ih =>
    have e := avg_congr (A := layer s S)
      (fun X hx => prescribe (mem_powersetCard.mp hx).1 c p A d)
    refine e.trans ?_
    rw [K5M2.avg_sum_fn (layer s S) (S \ A)
      (fun i X => c i^d * prescribed c p (insert i A) X),distinct,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨v,u⟩ := mem_sdiff.mp hi
    have h : (S \ A).erase i = S \ insert i A := by
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase,not_or]
      tauto
    rw [avg_mul_left,ih (insert_subset v sub),card_insert_of_notMem u,List.length_cons,h,
      show A.card+1+p.length = A.card+(p.length+1) by omega,mul_left_comm]

theorem distinct_mean (hs : s ≤ S.card) (c : Fin n → ℝ) (p : List ℕ) :
    avg (layer s S) (distinct c p) = inclusionProb S.card s p.length * distinct c p S := by
  have h := specified_mean hs c p (empty_subset S)
  unfold prescribed at h
  simpa using h

#print axioms swap
#print axioms prescribe
#print axioms distinct_mean
end Erdos1020.Slice.Traces.Sampling
