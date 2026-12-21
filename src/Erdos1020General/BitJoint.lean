import Erdos1020General.BitForms

/-! The twelve joint directions in the order used in the certificates.
The two tests may keep any chosen sublist. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {ι : Type*} [Fintype ι]
variable {M T : Row n} {G : Family n} {H : Row n → ℝ}

inductive Direction (n : ℕ) where
  | p (f : Row n → ℝ)
  | t (f : Row n → ℝ)
  | h (f : Row n → ℝ)

def Direction.onFlag (a : Direction n) (m r : ℕ) (G : Family n) : Feature n :=
  match a with
  | .p f => plain f
  | .t f => tested m r G f
  | .h f => hit f

def Direction.onRow (a : Direction n) (m r : ℕ) (G : Family n) (H : Row n → ℝ) : Row n → ℝ :=
  match a with
  | .p f => f
  | .t f => fun X => upperTest m r G H X*f X
  | .h f => nested (r-1) (fun Y => H Y*f Y)

theorem Direction.agree (a : Direction n) (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    Same r (project r H (a.onFlag m r G)) (a.onRow m r G H) := by
  cases a with
  | p f => exact project_plain _ _ _
  | t f => exact project_test m r G H f
  | h f =>
    rw [onFlag,onRow,hit_proj]
    exact fun _ _ => rfl

def directions (c : Fin n → ℝ) : Fin 12 → Direction n :=
  ![.p (lin c),.p (power c 2),.p (power c 3),.t (fun _ => 1),
    .h (fun _ => 1),.h (lin c),.h (fun Y => lin c Y^2),.t (lin c),
    .t (power c 2),.t (power c 3),.h (power c 2),.t (fun X => lin c X^2)]

def jointRows (m r : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin 12) :=
  (directions (label m r G H) i).onRow m r G H

def jointFlags (m r : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin 12) :=
  (directions (label m r G H) i).onFlag m r G

def keepLinear : Fin 11 → Fin 12 := ![0,1,2,4,5,6,7,8,9,10,11]
def keepBand : Fin 9 → Fin 12 := ![3,4,5,6,7,8,9,10,11]

theorem joint_first (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    let q := jointRows m r G H
    Positive (fun i j => linearGram r (q (keepLinear i)) (q (keepLinear j))) :=
  first_gram r (fun i => jointRows m r G H (keepLinear i))

theorem Frame.joint_tests (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let f := fun i => jointFlags m r G H (keepBand i)
    let q := fun i => jointRows m r G H (keepBand i)
    let a := jointResidual r H f q
    Positive (fun i j => W r q i j + lo r (n-r)*a i j) ∧
    Positive (fun i j => hi r (n-r)*a i j - W r q i j) :=
  (p.feature_band o (fun i => jointFlags m r G H (keepBand i))
    (fun i => jointRows m r G H (keepBand i))
      (fun i => (directions (label m r G H) (keepBand i)).agree m r G H)).two

theorem row_test (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    jointRows m r G H 3 = upperTest m r G H := by
  change (fun X => upperTest m r G H X * 1) = _
  simp

theorem row_hit (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    jointRows m r G H 4 = nested (r-1) H := by
  change nested (r-1) (fun Y => H Y * 1) = _
  simp

theorem Frame.row_first (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (i : Fin 12) :
    let q := jointRows m r G H
    linearGram r (q 3) (q i) = lowWeight (m+1) r * cov r (q i) (q 0) := by
  dsimp only
  rw [row_test]
  exact p.gram_test _ _ _

theorem Frame.row_move (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (i : Fin 12) :
    let q := jointRows m r G H
    ip r (D r (q 3)) (q i) = lowWeight (m+1) r *
      (ip r (slack m r G H) (q i) - avgSlack m r G H * mean r (q i)) ∧
    ip r (D r (q 4)) (q i) = ip r (secondField r H) (q i) := by
  have hr := p.hr
  dsimp only
  rw [row_test,row_hit,← second_eq p.within.le]
  refine ⟨?_,rfl⟩
  unfold ip EMC.Spec.dot mean
  simp_rw [D_test p.hm (show 2 ≤ r by omega),mul_assoc,sub_mul,avg_mul_left,avg_sub,avg_mul_left]

#print axioms joint_first
#print axioms Frame.joint_tests
#print axioms Frame.row_first
#print axioms Frame.row_move
end Erdos1020.Slice.Traces
