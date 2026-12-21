import Erdos1020General.DrawCompare

/-! Distinguish a draw in a product and expand its multiplicity. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s r d : ℕ} {S : Row n} {c : Fin n → ℝ}

theorem independent.add (S : Row n) (c : Fin n → ℝ) (s : ℕ) (f g : ℝ → ℝ) :
    independent S c s (fun x => f x + g x) = independent S c s f + independent S c s g := by
  induction s generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [independent,independent,independent,← avg_add]
    exact avg_congr fun i _ => ih _ _

theorem independent.scale (S : Row n) (c : Fin n → ℝ) (s : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    independent S c s (fun x => a * f x) = a * independent S c s f := by
  induction s generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [independent,independent,← avg_mul_left]
    exact avg_congr fun i _ => ih _

theorem independent.constant (hS : S.Nonempty) (c : Fin n → ℝ) (s : ℕ) (a : ℝ) :
    independent S c s (fun _ => a) = a := by
  induction s with
  | zero => rfl
  | succ k ih => rw [independent]; simp_rw [ih]; exact avg_const hS a

theorem independent.sum {ι : Type*} (S : Row n) (c : Fin n → ℝ)
    (s : ℕ) (A : Finset ι) (f : ι → ℝ → ℝ) :
    independent S c s (fun x => ∑ j ∈ A, f j x) = ∑ j ∈ A, independent S c s (f j) := by
  induction s generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [independent]
    simp_rw [ih (fun j x => f j (_ + x))]
    rw [K5M2.avg_sum_fn S A (fun j i => independent S c k (fun x => f j (c i+x)))]
    rfl

theorem independent.distinguish (S : Row n) (c : Fin n → ℝ) (s : ℕ) (f : ℝ → ℝ) :
    independent S c (s+1) (fun x => x*f x) =
      ((s:ℝ)+1)*avg S (fun i => c i*independent S c s (fun x => f (c i+x))) := by
  induction s generalizing f with
  | zero => simp [independent]
  | succ k ih =>
    let g (i j : Fin n) := c j*independent S c k (fun x => f (c i+(c j+x)))
    have eq (i : Fin n) :
        independent S c (k+1) (fun x => (c i+x)*f (c i+x)) =
          c i*independent S c (k+1) (fun x => f (c i+x)) +
          ((k:ℝ)+1)*avg S (g i) := by
      simp only [add_mul (c i)]
      rw [independent.add,independent.scale,ih (fun x => f (c i+x))]
    have e : avg S (fun i => avg S (g i)) =
        avg S (fun j => c j*independent S c (k+1) (fun x => f (c j+x))) := by
      rw [avg_swap]
      refine avg_congr fun j _ => ?_
      rw [independent,← avg_mul_left]
      exact avg_congr fun i _ => by simp only [g,add_left_comm (c i) (c j)]
    conv_lhs => rw [independent]
    simp_rw [eq]
    rw [avg_add,avg_mul_left,e,Nat.cast_succ]
    ring

def moment (S : Row n) (c : Fin n → ℝ) (s d : ℕ) :=
  independent S c s fun x => x^d

theorem moment.step (S : Row n) (c : Fin n → ℝ) (s d : ℕ) :
    moment S c (s+1) (d+1) = ∑ j ∈ range (d+1),
        (d.choose j : ℝ) * (((s:ℝ)+1)*avg S (fun i => c i^(j+1))) * moment S c s (d-j) := by
  have e (i : Fin n) :
      c i * independent S c s (fun x => (c i+x)^d) =
        ∑ j ∈ range (d+1), (d.choose j : ℝ)* c i^(j+1) * moment S c s (d-j) := by
    have ep (x : ℝ) : (c i+x)^d = ∑ j ∈ range (d+1), (d.choose j : ℝ)*c i^j * x^(d-j) := by
      rw [add_pow]
      exact sum_congr rfl fun j _ => by ring
    simp_rw [ep]
    rw [independent.sum S c s _ (fun j x => (d.choose j : ℝ)*c i^j*x^(d-j)),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [independent.scale,pow_succ,moment]
    ring
  unfold moment
  conv_lhs =>
    arg 4; ext x; rw [pow_succ']
  rw [independent.distinguish S c s (fun x => x^d)]
  simp_rw [e]
  rw [K5M2.avg_sum_fn S _ (fun j i => (d.choose j : ℝ)* c i^(j+1) * moment S c s (d-j)),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [avg_mul_right,avg_mul_left,moment]
  ring

#print axioms independent.constant
#print axioms independent.distinguish
#print axioms moment.step
end Erdos1020.Slice.Traces.Draw
