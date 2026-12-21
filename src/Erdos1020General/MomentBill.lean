import Erdos1020General.MomentBounds

/-! Check the actual column order, including positions zero and four used by the sign test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains

def validList (xs : List Column) : Bool :=
  xs.all fun col => col.all fun k => decide (Key.valid k)

def layout (xs : List Column) (size : ℕ) : Bool :=
  xs.length == size && xs[0]? == some [] && xs[4]? == some [.v] && validList xs

def bill (q : Draw.Data) : List Column → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => rounded q x == y && bill q xs ys
  | _, _ => false

theorem bill_iff (q : Draw.Data) (xs : List Column) (ys : List ℕ) :
    bill q xs ys = true ↔ xs.map (rounded q) = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [bill]
  | cons x xs ih => cases ys <;> simp [bill,ih]

theorem valid_list {xs : List Column} (h : validList xs = true) :
    ∀ x ∈ xs, ∀ k ∈ x, Key.valid k := by
  simpa only [validList,List.all_eq_true,decide_eq_true_eq] using h

structure Covered (k r : ℕ) (z : Region) (size : ℕ) (xs : List Column) (ys : List ℕ) : Prop where
  shape : layout xs size = true
  checks : bill (values k r z) xs ys = true

variable {xs : List Column} {ys : List ℕ} {k d : ℕ} {z : Region}

theorem Covered.unpack (h : Covered k r z d xs ys) :
    xs.length = d ∧ xs[0]? = some [] ∧ xs[4]? = some [.v] ∧
    (∀ x ∈ xs, ∀ i ∈ x, Key.valid i) ∧ xs.map (rounded (values k r z)) = ys := by
  have t := h.shape
  simp only [layout,Bool.and_eq_true,beq_iff_eq] at t
  exact ⟨t.1.1.1,t.1.1.2,t.1.2,valid_list t.2,(bill_iff _ _ _).mp h.checks⟩

def rowAt (xs : List Column) (i : ℕ) : Column := xs[i]?.getD []
def feeAt (ys : List ℕ) (i : ℕ) : ℝ := ys[i]?.getD 0

theorem Covered.absolute {u : Setup n m r} (h : Covered (m+1) r z d xs ys)
    (su : Meets u z) (i : ℕ) (hi : i < d) :
    |eval u (rowAt xs i)| ≤ feeAt ys i := by
  obtain ⟨l,_,_,ok,rfl⟩ := h.unpack
  have v : i < xs.length := by omega
  have e := column_bound su xs[i] (ok _ (List.getElem_mem _))
  simpa only [rowAt,feeAt,List.getElem?_map,List.getElem?_eq_getElem v,Option.map_some,
    Option.getD_some] using e

theorem Covered.special {u : Setup n m r} (h : Covered (m+1) r z d xs ys) :
    eval u (rowAt xs 0) = 1 ∧ eval u (rowAt xs 4) = variance r u.c := by
  obtain ⟨_,a,b,_⟩ := h.unpack
  simp [rowAt,a,b,eval,Key.value]

theorem changed_odd : bill (profile 0) [[.moment .g (.raw [7])]] [13726] = false := by
  decide +kernel

#print axioms bill_iff
#print axioms Covered.absolute
#print axioms Covered.special
#print axioms changed_odd
end Erdos1020.Slice.Traces.Moments
