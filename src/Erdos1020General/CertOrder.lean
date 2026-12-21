import Erdos1020General.CertConclusion

/-! Identifying each stored triangular row with its term in a Gram sum. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

def tri (d : ℕ) := d*(d+1)/2

def position (i j : ℕ) := tri (max i j) + min i j

def matrix (f : ℕ → ℝ) (o d : ℕ) (i j : Fin d) : ℝ :=
  f (o + position i.val j.val)

theorem matrix.symm (f : ℕ → ℝ) (o d : ℕ) (i j : Fin d) :
    matrix f o d i j = matrix f o d j i := by
  simp only [matrix,position,max_comm i.val, min_comm i.val]

theorem matrix.lower (f : ℕ → ℝ) (o d : ℕ) (i j : Fin d) (h : j ≤ i) :
    matrix f o d i j = f (o + (tri i.val + j.val)) := by
  have g : j.val ≤ i.val := h
  simp only [matrix,position,max_eq_left g,min_eq_right g]

theorem tri_step (d : ℕ) : tri (d+1) = tri d+(d+1) := by
  unfold tri
  rw [show (d+1)*(d+1+1)=d*(d+1)+2*(d+1) by ring]
  omega

theorem tri_sum (d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (tri d), f i =
      ∑ i ∈ range d, ∑ j ∈ range (i+1), f (tri i+j) := by
  induction d with
  | zero => simp [tri]
  | succ d ih =>
    rw [tri_step,sum_range_add,ih]
    conv_rhs => rw [sum_range_succ]

theorem tri_fin (d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (tri d), f i =
      ∑ i : Fin d, ∑ j ∈ univ.filter (· ≤ i), f (tri i.val + j.val) := by
  rw [tri_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => Eq.symm ?_
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hj).2)
  · intro x _ y _ h
    exact Fin.ext h
  · intro j hj
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨⟨j,lt_of_le_of_lt le i.isLt⟩,mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩
  exact fun _ _ => rfl

def Represents (w : ℕ → ℝ) (o d : ℕ) (R : Fin d → Fin d → ℝ) :=
  ∀ i j : Fin d, j ≤ i → matrix w o d i j = triangular R i j

theorem sum_block {w : ℕ → ℝ} {o d : ℕ} {R : Fin d → Fin d → ℝ}
    (h : Represents w o d R) (f : ℕ → ℝ) :
    ∑ i ∈ range (tri d), w (o+i) * f (o+i) = lowerSum (triangular R) (matrix f o d) := by
  rw [tri_fin]
  unfold lowerSum
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have l := (mem_filter.mp hj).2
  rw [← h i j l,matrix.lower _ _ _ _ _ l,matrix.lower _ _ _ _ _ l]

def extent : List ℕ → ℕ
  | [] => 0
  | d :: ds => tri d + extent ds

def Valid (f : ℕ → ℝ) (o : ℕ) : List ℕ → Prop
  | [] => True
  | d :: ds => Positive (matrix f o d) ∧ Valid f (o+tri d) ds

def Factored (w : ℕ → ℝ) (o : ℕ) : List ℕ → Prop
  | [] => True
  | d :: ds => (∃ R, Represents w o d R) ∧ Factored w (o+tri d) ds

theorem blocks_sum {w f : ℕ → ℝ} {o : ℕ} {ds : List ℕ} (a : Valid f o ds)
    (b : Factored w o ds) :
    ∃ B : Fin ds.length → Block,
      ∑ i ∈ range (extent ds), w (o+i)*f (o+i) = ∑ j, (B j).value := by
  induction ds generalizing o with
  | nil => exact ⟨fun i => Fin.elim0 i,by simp [extent]⟩
  | cons d ds ih =>
    rw [Valid] at a
    rw [Factored] at b
    obtain ⟨R,hR⟩ := b.1
    obtain ⟨B,hB⟩ := ih a.2 b.2
    let x : Block := ⟨d,d,matrix f o d,R,matrix.symm f o d,a.1⟩
    refine ⟨Fin.cons x B,?_⟩
    rw [extent,sum_range_add,sum_block hR]
    simp only [List.length_cons,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc,hB]
    rfl

#print axioms tri_fin
#print axioms sum_block
#print axioms blocks_sum
end Erdos1020.Slice.Certificate
