import Erdos1020General.RuleAll

/-! Sort the local powers, absorb zero exponents, and fix the order of the field pairs. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def positiveList : List ℕ → List ℕ
  | [] => []
  | 0 :: p => positiveList p
  | (a+1) :: p => (a+1) :: positiveList p

def zeroFactor (s : ℕ) : List ℕ → ℝ
  | [] => 1
  | 0 :: p => s * zeroFactor s p
  | (_+1) :: p => zeroFactor s p

def orderedList (p : List ℕ) := (positiveList p).insertionSort (· ≤ ·)

theorem order_literal : orderedList [2,0,1,1,4,0] = [1,1,2,4] := rfl

theorem mono_positive (c : Fin n → ℝ) (p : List ℕ) (X : Row n) :
    monomial c p X = zeroFactor X.card p * monomial c (positiveList p) X := by
  induction p with
  | nil => simp [positiveList,zeroFactor]
  | cons a p ih =>
    cases a with
    | zero =>
      rw [mono_cons,zeroFactor,positiveList,ih,mul_assoc]
      simp [power]
    | succ a =>
      rw [mono_cons,zeroFactor,positiveList,mono_cons,ih,mul_left_comm]

theorem mono_ordered (c : Fin n → ℝ) (p : List ℕ) (X : Row n) :
    monomial c p X = zeroFactor X.card p * monomial c (orderedList p) X := by
  rw [mono_positive,orderedList,mono_perm c (List.perm_insertionSort (· ≤ ·) (positiveList p)).symm]

def Sample.sort : Sample → Sample
  | .raw p => .raw (orderedList p)
  | .field t p => .field t (orderedList p)
  | .square .U .J => .square .J .U
  | .square b t => .square b t

def Sample.coeff (s : ℕ) : Sample → ℝ
  | .raw p | .field _ p => zeroFactor s p
  | .square _ _ => 1

theorem chosen_card (a : Tag) {X Y : Row n} (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) :
    (a.choose X Y).card = a.rank r := by
  unfold Tag.choose Tag.rank
  split
  · exact (mem_powersetCard.mp hy).2
  exact (mem_powersetCard.mp hx).2

theorem Sample.sort_eq (f : Sample) (u : Setup n m r) (a : Tag) {X Y : Row n}
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) :
    f.expr u a X Y = f.coeff (a.rank r) * f.sort.expr u a X Y := by
  cases f with
  | raw p => rw [expr,sort,expr,coeff,mono_ordered,chosen_card a hx hy]
  | field t p => rw [expr,sort,expr,coeff,mono_ordered,chosen_card a hx hy,mul_left_comm]
  | square b t => cases b <;> cases t <;> simp only [expr,sort,coeff,one_mul,mul_comm]

def Book.withKeys (v : Book n m r) (f : Key → ℝ) : Book n m r := ⟨f,v.kernel⟩

theorem Book.withKeys_eq (v : Book n m r) {f : Key → ℝ} (h : ∀ k, f k = v.get k) :
    v.withKeys f = v := by rw [withKeys,funext h]

def Book.sortKey (v : Book n m r) : Key → ℝ
  | .moment a f => f.coeff (a.rank r)*v.get (.moment a f.sort)
  | .bin a d j f => f.coeff (a.rank r)*v.bin a d j f.sort
  | k => v.get k

def Book.sorted (v : Book n m r) := v.withKeys v.sortKey

theorem sorted_eq (u : Setup n m r) : u.book.sorted = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  cases k <;> try rfl
  · rename_i a f
    rw [Book.sortKey,read_sample,read_sample,← JointAvg.scale]
    refine JointAvg.congr fun X hx Y hy => ?_
    rw [f.sort_eq u a hx hy,mul_left_comm]
  rename_i a d j f
  change _ = u.book.bin a d j f
  rw [Book.sortKey,read_bin,read_bin,← JointAvg.scale]
  refine JointAvg.congr fun X hx Y hy => ?_
  rw [f.sort_eq u a hx hy]
  ring

#print axioms mono_ordered
#print axioms Sample.sort_eq
#print axioms sorted_eq
end Erdos1020.Slice.Traces.Moments
