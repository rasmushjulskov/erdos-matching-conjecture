import Erdos1020General.RuleSecond

/-! Flatten the second-degree spectral constraint and the four-by-four mixed form. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ} {a b : ℝ}

def squareForm (a b : ℝ) (P Q R : Array2 d) : Array2 d :=
  fun i j => (b-a)*Q i j + a*b*P i j - R i j

theorem form_scaled (x : Fin d → ℝ) (A : Array2 d) (c : ℝ) :
    form x x (fun i j => c*A i j) = c*form x x A := by
  simp only [form,mul_left_comm (x _) c _,← mul_sum]

theorem squareForm_pos {P Q R : Array2 d} (h : MatrixBand a b P Q R) :
    Positive (squareForm a b P Q R) := by
  unfold squareForm
  rw [Positive.sub_iff]
  intro x
  rw [form_affine x (fun i j => (b-a)*Q i j) P (a*b),form_scaled]
  exact (h.1 x).2.2

def mixedForm (P Q R : Array2 2) : Array2 4 :=
  ![![P 0 0,P 0 1,Q 0 0,Q 1 0],
    ![P 1 0,P 1 1,Q 0 1,Q 1 1],
    ![Q 0 0,Q 0 1,R 0 0,R 0 1],
    ![Q 1 0,Q 1 1,R 1 0,R 1 1]]

theorem mixedForm_pos {P Q R : Array2 2} (h : MatrixBand a b P Q R) :
    Positive (mixedForm P Q R) := by
  intro x
  let v : Fin 2 → ℝ := ![x 0,x 1]
  let w : Fin 2 → ℝ := ![x 2,x 3]
  have e : form x x (mixedForm P Q R) = form v v P + 2 * form w v Q + form w w R := by
    simp [v,w,form,mixedForm,Fin.sum_univ_succ]
    ring
  rw [e]
  exact h.2 v w

def Book.baseTests (v : Book n m r) : List Sheet :=
  ⟨2,v.baseL⟩ :: spectrum n r v.baseR v.baseW ++
    [⟨2,squareForm (lo r (n-r)) (hi r (n-r)) v.baseR v.baseW v.baseZ⟩,
     ⟨4,mixedForm v.baseR v.baseW v.baseZ⟩]

theorem Admissible.baseTests (h : Admissible u z) : ∀ a ∈ u.book.baseTests, a.holds := by
  have l : Positive u.book.baseL := by rw [h.baseL]; exact first_gram _ _
  have s := squareForm_pos h.baseBand
  have m' := mixedForm_pos h.baseBand
  simp only [Book.baseTests,spectrum,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies]
  exact ⟨l,h.baseBand.two.1,h.baseBand.two.2,s,m',fun _ => trivial⟩

def baseRows (n m r : ℕ) (_z : Region) (v : Book n m r) : List ℝ :=
  v.baseScalars ++ [v.cliqueScalar] ++ package v.baseTests

theorem sizes_base (n m r : ℕ) (z : Region) (v : Book n m r) :
    (baseRows n m r z v).length = 26 := by
  rw [baseRows,List.length_append,package_size]
  change 4 + Certificate.extent [2,2,2,2,4] = 26
  decide +kernel

#print axioms squareForm_pos
#print axioms mixedForm_pos
#print axioms Admissible.baseTests
#print axioms sizes_base
end Erdos1020.Slice.Traces.Moments
