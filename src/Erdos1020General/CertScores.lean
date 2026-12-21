import Erdos1020General.CertOrder

/-! A prefix of equalities followed by a list of triangular matrix blocks. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {n e : ℕ} {ds : List ℕ} {J : Type*} [Fintype J]

def readAt (v : Fin n → ℝ) (i : ℕ) := if h : i < n then v ⟨i,h⟩ else 0

theorem readAt.fin (v : Fin n → ℝ) (i : Fin n) : readAt v i.val = v i := by
  simp [readAt,i.isLt]

def Feasible (e : ℕ) (ds : List ℕ) (v : Fin n → ℝ) :=
  (∀ i : Fin e, readAt v i.val = 0) ∧ Valid (readAt v) e ds

def scores (a : Fin n → J → ℝ) (z : J → ℝ) (i : Fin n) := ∑ j, a i j * z j

theorem score_eq (w : Fin n → ℝ) (a : Fin n → J → ℝ) (z : J → ℝ) :
    value w a z = ∑ i ∈ range n, readAt w i * readAt (scores a z) i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [readAt.fin]
  rfl

theorem factor_value {w : Fin n → ℝ} {a : Fin n → J → ℝ} {z : J → ℝ}
    (size : n = e + extent ds) (h : Feasible e ds (scores a z))
    (p : Factored (readAt w) e ds) : Decomposed (value w a z) := by
  obtain ⟨B,hB⟩ := blocks_sum h.2 p
  refine ⟨ds.length,e,B,fun i => readAt (scores a z) i.val,
    fun i => readAt w i.val,h.1,?_⟩
  rw [score_eq]
  conv_lhs => arg 1; rw [size]
  rw [sum_range_add,hB,add_comm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => readAt w i * readAt (scores a z) i) e).symm

theorem valid_append {f : ℕ → ℝ} {o : ℕ} {xs ys : List ℕ} :
    Valid f o (xs++ys) ↔ Valid f o xs ∧ Valid f (o+extent xs) ys := by
  induction xs generalizing o with
  | nil => simp [Valid,extent]
  | cons d xs ih => simp only [List.cons_append,Valid,ih,extent,add_assoc,and_assoc]

theorem factored_append {w : ℕ → ℝ} {o : ℕ} {xs ys : List ℕ} :
    Factored w o (xs++ys) ↔ Factored w o xs ∧ Factored w (o+extent xs) ys := by
  induction xs generalizing o with
  | nil => simp [Factored,extent]
  | cons d xs ih => simp only [List.cons_append,Factored,ih,extent,add_assoc,and_assoc]

theorem scalar_valid {f : ℕ → ℝ} {o : ℕ} :
    Valid f o (List.replicate n 1) ↔ ∀ i < n, 0 ≤ f (o+i) := by
  induction n generalizing o with
  | zero => simp [Valid]
  | succ n ih =>
    rw [List.replicate_succ,Valid,ih]
    have eq : Positive (matrix f o 1) ↔ 0 ≤ f o := by
      constructor
      · intro h
        simpa [form,matrix,position,tri] using h (fun _ => 1)
      intro h v
      simpa [form,matrix,position,tri,sq,mul_assoc] using mul_nonneg (sq_nonneg (v 0)) h
    rw [eq,show tri 1=1 by decide]
    constructor
    · rintro ⟨a,b⟩ (_|i) hi
      · exact a
      simpa only [add_assoc,add_comm 1 i] using b i (Nat.lt_of_succ_lt_succ hi)
    intro h
    refine ⟨h 0 (Nat.succ_pos _),fun i hi => ?_⟩
    simpa only [add_assoc,add_comm 1 i] using h (i+1) (Nat.succ_lt_succ hi)


#print axioms factor_value
#print axioms valid_append
#print axioms factored_append
#print axioms scalar_valid
end Erdos1020.Slice.Certificate
