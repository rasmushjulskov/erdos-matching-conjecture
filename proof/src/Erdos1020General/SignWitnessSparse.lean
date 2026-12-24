import Erdos1020General.SignWitnessGram

/-! Column-major sparse numerators with an optional absolute error in the
same units. Duplicate entries add. There is no assumption about the
support, the order of the rows, or the absence of repeated entries. -/

open Finset
namespace Erdos1020.Slice.SignWitness

structure Entry where
  row : ℕ
  num : Z
  err : ℕ

abbrev Col := List Entry
abbrev Table := List Col

def atCol (a : Table) (j : ℕ) : Col := a[j]?.getD []

def numAt (i : ℕ) : Col → Z
  | [] => Z.zero
  | x :: xs => (if i = x.row then x.num else Z.zero).add (numAt i xs)

def errAt (i : ℕ) : Col → ℕ
  | [] => 0
  | x :: xs => (if i = x.row then x.err else 0) + errAt i xs

def weight (n : ℕ) (w : ℕ → Z) (i : ℕ) := if i < n then w i else Z.zero

def residual (n : ℕ) (w : ℕ → Z) : Col → Z
  | [] => Z.zero
  | x :: xs => ((weight n w x.row).mul x.num).add (residual n w xs)

def error (n : ℕ) (w : ℕ → Z) : Col → ℕ
  | [] => 0
  | x :: xs => (weight n w x.row).absN*x.err + error n w xs

theorem single (n i : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    (∑ j : Fin n, f j.val * (if j.val = i then x else 0)) =
      (if i < n then f i else 0) * x := by
  by_cases h : i < n
  · rw [ite_eq_left h,sum_eq_single (⟨i,h⟩ : Fin n)]
    · simp
    · intro a _ ne
      rw [ite_eq_right (show a.val ≠ i from fun p => ne (Fin.ext p)),mul_zero]
    simp
  rw [ite_eq_right h,zero_mul]
  exact sum_eq_zero fun j _ => by rw [ite_eq_right (by omega : j.val ≠ i),mul_zero]

theorem residual_val (n : ℕ) (w : ℕ → Z) (xs : Col) :
    (residual n w xs).val = ∑ i : Fin n, realVec n w i * (numAt i.val xs).val := by
  induction xs with
  | nil => simp [residual,numAt]
  | cons x xs ih =>
    simp only [residual,numAt,Z.val_add,Z.val_mul,apply_ite Z.val,Z.val_zero,
      mul_add,sum_add_distrib,ih,weight]
    unfold realVec
    rw [single n x.row (fun i => (w i).val) x.num.val]

theorem error_val (n : ℕ) (w : ℕ → Z) (xs : Col) :
    (error n w xs : ℝ) = ∑ i : Fin n, |realVec n w i| * (errAt i.val xs : ℝ) := by
  induction xs with
  | nil => simp [error,errAt]
  | cons x xs ih =>
    simp only [error,errAt,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,
      Z.abs_cast,mul_add,sum_add_distrib,ih,weight,apply_ite Z.val,Z.val_zero,apply_ite abs,abs_zero]
    unfold realVec
    rw [single n x.row (fun i => |(w i).val|) (x.err:ℝ)]

/-- Traverse the actual fee list once. The proof compares this inexpensive
recursion with a sum over the complete finite set of column indices. -/
def scan (f : ℕ → ℕ → Col → Z) (o : ℕ) (a : Table) : List ℕ → Z
  | [] => Z.zero
  | b :: bs => (f o b (a.headD [])).add (scan f (o+1) a.tail bs)

theorem scan_val (f : ℕ → ℕ → Col → Z) (o : ℕ) (a : Table) (bs : List ℕ) :
    (scan f o a bs).val =
      ∑ j ∈ range bs.length, (f (o+j) (bs[j]?.getD 0) (atCol a j)).val := by
  induction bs generalizing o a with
  | nil => simp [scan]
  | cons b bs ih =>
    rw [scan,Z.val_add,ih,List.length_cons,sum_range_succ',add_comm]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [show o+1+j = o+(j+1) by omega]
      cases a <;> simp [atCol]
    cases a <;> simp [atCol]

theorem scan_fin (f : ℕ → ℕ → Col → Z) (a : Table) {bs : List ℕ} {n : ℕ}
    (h : bs.length = n) :
    (scan f 0 a bs).val =
      ∑ j : Fin n, (f j.val (bs[j.val]?.getD 0) (atCol a j.val)).val := by
  rw [scan_val,h,← Fin.sum_univ_eq_sum_range]
  simp only [zero_add]

#print axioms residual_val
#print axioms error_val
#print axioms scan_fin
end Erdos1020.Slice.SignWitness
