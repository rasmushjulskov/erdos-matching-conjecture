import Erdos1020General.RuleRead

/-! Packing a list of positive forms in the lower-triangle convention. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate
variable {d : ℕ}

structure Sheet where
  dim : ℕ
  cell : Fin dim → Fin dim → ℝ

def Sheet.holds (a : Sheet) := Positive a.cell

def symPart (M : Fin d → Fin d → ℝ) (i j : Fin d) := (M i j + M j i)/2

theorem sym_part (M : Fin d → Fin d → ℝ) (h : Positive M) : Positive (symPart M) := by
  intro v
  have eq : form v v (symPart M) = form v v M := by
    have e : (∑ i, ∑ j, v i*(v j*M j i)) = ∑ i, ∑ j, v i*(v j*M i j) := by
      conv_lhs => rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    simp only [form,mul_sum,symPart,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,e]
    ring
  rw [eq]
  exact h v

def Sheet.cellAt (a : Sheet) (i j : ℕ) :=
  if hi : i < a.dim then
    if hj : j < a.dim then symPart a.cell ⟨i,hi⟩ ⟨j,hj⟩ else 0
  else 0

def Sheet.sliceRows (a : Sheet) : ℕ → List ℝ
  | 0 => []
  | i+1 => a.sliceRows i ++ List.ofFn (fun j : Fin (i+1) => a.cellAt i j.val)

def Sheet.pack (a : Sheet) := a.sliceRows a.dim

theorem Sheet.slice_size (a : Sheet) (k : ℕ) :
    (a.sliceRows k).length = Certificate.tri k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sliceRows,List.length_append,ih,List.length_ofFn,tri_step]

theorem Sheet.slice_at (a : Sheet) (k i j : ℕ) (h : i < k) (v : j ≤ i) :
    (a.sliceRows k)[Certificate.tri i+j]? = some (a.cellAt i j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sliceRows]
    rcases (show i ≤ k by omega).eq_or_lt with rfl|e
    · rw [List.getElem?_append_right (by rw [slice_size]; omega),slice_size,
        Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
        List.getElem_ofFn]
    have q : Certificate.tri i+j < (a.sliceRows k).length :=
      (List.getElem?_eq_some_iff.mp (ih e)).choose
    rw [List.getElem?_append_left q,ih e]

theorem Sheet.unpack (a : Sheet) (i j : Fin a.dim) :
    a.pack[position i.val j.val]? = some (symPart a.cell i j) := by
  rcases le_total j.val i.val with ge|le
  · rw [pack,position,max_eq_left ge,min_eq_right ge,a.slice_at _ _ _ i.isLt ge]
    simp only [cellAt,i.isLt,j.isLt,↓reduceDIte]
  rw [pack,position,max_eq_right le,min_eq_left le,a.slice_at _ _ _ j.isLt le]
  simp only [cellAt,i.isLt,j.isLt,↓reduceDIte,symPart,add_comm (a.cell j i)]

def package : List Sheet → List ℝ
  | [] => []
  | s::ss => s.pack ++ package ss

theorem package_size (ss : List Sheet) :
    (package ss).length = extent (ss.map Sheet.dim) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [package,List.length_append,Sheet.pack,Sheet.slice_size,ih,
    List.map_cons,extent]

def Align (f : ℕ → ℝ) (o : ℕ) (a : List ℝ) :=
  ∀ i x, a[i]? = some x → f (o+i) = x

theorem Align.split {f : ℕ → ℝ} {o : ℕ} {a b : List ℝ} (h : Align f o (a++b)) :
    Align f o a ∧ Align f (o+a.length) b := by
  constructor
  · intro i x e
    have s := (List.getElem?_eq_some_iff.mp e).choose
    exact h i x (by rw [List.getElem?_append_left s,e])
  intro i x e
  rw [add_assoc]
  exact h _ x (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,e])

theorem valid_pack {ss : List Sheet} {f : ℕ → ℝ} {o : ℕ}
    (h : ∀ s ∈ ss, s.holds) (e : Align f o (package ss)) :
    Certificate.Valid f o (ss.map Sheet.dim) := by
  induction ss generalizing o with
  | nil => trivial
  | cons s ss ih =>
    rw [package] at e
    obtain ⟨a,b⟩ := e.split
    rw [Sheet.pack,Sheet.slice_size] at b
    rw [List.map_cons,Certificate.Valid]
    refine ⟨?_,ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) b⟩
    rw [show matrix f o s.dim = symPart s.cell from funext fun i =>
      funext fun j => a _ _ (s.unpack i j)]
    exact sym_part _ (h s List.mem_cons_self)

#print axioms sym_part
#print axioms Sheet.slice_at
#print axioms Sheet.unpack
#print axioms package_size
#print axioms valid_pack
end Erdos1020.Slice.Traces.Moments
