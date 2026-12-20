import Erdos1020General.CertResidual

/-! Exact collection of columns by convolution, without hypotheses
on the degree of the scalar functions. The zeroth entry is indexed
by none, whose basis value is one. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {I J R S T : Type*} [Fintype I] [Fintype R] [Fintype S] [Fintype T]

def basis (x : R → ℝ) : Option R → ℝ
  | none => 1
  | some i => x i

def Coeff.entry (p : Coeff R) : Option R → ℝ
  | none => p.center
  | some i => p.tail i

def array (p : Option R → ℝ) : Coeff R := ⟨p none,fun i => p (some i)⟩

theorem array_val (p : Option R → ℝ) (x : R → ℝ) :
    (array p).val x = ∑ r, p r * basis x r := by
  rw [Fintype.sum_option]
  simp only [basis,mul_one,array,Coeff.val]

theorem entry_val (p : Coeff R) (x : R → ℝ) :
    p.val x = ∑ r, p.entry r * basis x r := array_val p.entry x

variable [DecidableEq T]

def conv (add : Option R → Option S → Option T) (p : Coeff R) (q : Coeff S) :=
  array (fun t => ∑ r, ∑ s, if add r s = t then p.entry r * q.entry s else 0)

def compatible (add : Option R → Option S → Option T)
    (x : R → ℝ) (y : S → ℝ) (t : T → ℝ) :=
  ∀ r s, basis t (add r s) = basis x r * basis y s

omit [DecidableEq T] in
theorem triple_swap (f : R → S → T → ℝ) :
    (∑ t, ∑ r, ∑ s, f r s t) = ∑ r, ∑ s, ∑ t, f r s t := by
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem conv_val {add : Option R → Option S → Option T} {x : R → ℝ} {y : S → ℝ} {t : T → ℝ}
    (h : compatible add x y t) (p : Coeff R) (q : Coeff S) :
    (conv add p q).val t = p.val x * q.val y := by
  rw [conv,array_val,entry_val p,entry_val q,sum_mul]
  simp only [sum_mul]
  rw [triple_swap (fun r s v => (if add r s = v then p.entry r * q.entry s else 0) * basis t v)]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (add r s)]
  · rw [ite_eq_left rfl,h r s]; ring
  · intro j _ ne
    rw [ite_eq_right ne.symm,zero_mul]
  simp

def total (q : I → Coeff T) := array fun t => ∑ i, (q i).entry t

omit [DecidableEq T] in
theorem total_val (q : I → Coeff T) (t : T → ℝ) :
    (total q).val t = ∑ i, (q i).val t := by
  rw [total,array_val]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (entry_val (q i) t).symm

def columns (add : Option R → Option S → Option T) (w : I → Coeff R) (A : I → J → Coeff S)
    (j : J) := total fun i => conv add (w i) (A i j)

theorem collected {add : Option R → Option S → Option T} {x : R → ℝ} {y : S → ℝ} {t : T → ℝ}
    (h : compatible add x y t) (w : I → Coeff R) (A : I → J → Coeff S) :
    Collects w A (columns add w A) x y t := by
  intro j
  rw [columns,total_val]
  exact sum_congr rfl fun _ _ => conv_val h _ _

#print axioms conv_val
#print axioms collected
end Erdos1020.Slice.Certificate
