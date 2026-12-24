import Erdos1020General.NodePairs

/-! The two nodes have consecutive denominators. Their weighted contributions telescope exactly. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

theorem tandem (i : ℕ) (z : ℝ) :
    z-p.d+p.base (i+1) = z+p.C+p.base i := by
  rw [base,base,Nat.cast_succ,B]
  ring

theorem tandem_step (i : ℕ) (hx : p.Safe x) :
    (x+p.base (i+1))*p.term (i+1) [x] = p.step i*p.term i [x] := by
  rw [p.rec_step i hx,show p.term (i+1) [] = 0 by rw [term],zero_add]

theorem roll (i : ℕ) (h : 0 ≤ z) :
    (z-p.d+p.a)*p.term i [z-p.d] = (z+p.C+p.base i)*p.term i [z+p.C] := by
  induction i with
  | zero =>
    rw [p.atom_zero (p.left h),show p.base 0 = p.a by simp [base],p.atom_zero (p.right h)]
  | succ i e =>
    rw [p.tandem_step i (p.right h),p.atom_succ,p.tandem i z,← mul_div_assoc,
      mul_left_comm _ (p.step i),e,mul_left_comm (p.step i),mul_div_cancel_left₀ _
        ((p.right h).den i).ne']

theorem share (i : ℕ) (h : 0 ≤ z) :
    p.tau * ((p.C*(p.theta z- -p.d)*p.term i [z-p.d] +
      p.d*(p.theta z-p.C)*p.term i [z+p.C])/p.B) =
    (z+p.C+p.base i)*p.term i [z+p.C]-p.step i*p.term i [z+p.C] := by
  have t : p.tau*p.theta z = z := mul_div_cancel₀ _ p.tp.ne'
  have r := congrArg (p.C * ·) (p.roll i h)
  have f := congrArg (fun s => s*p.term i [z-p.d]) t
  have g := congrArg (fun s => s*p.term i [z+p.C]) t
  have u := congrArg (fun s => p.C*s*p.term i [z-p.d]) p.td
  have v := congrArg (fun s => p.C*s*p.term i [z+p.C]) p.td
  rw [← mul_div_assoc,div_eq_iff p.bp.ne']
  unfold base at r ⊢
  unfold step
  unfold B at r ⊢
  linarith only [r,congrArg (p.C * ·) f,congrArg (p.d * ·) g,u,v]

theorem telescoping (n : ℕ) (h : 0 ≤ z) :
    p.tau*p.chord n z 0 = 1-p.step n*p.term n [z+p.C] := by
  have e : p.tau*p.chord n z 0 =
      ∑ i ∈ range (n+1), ((z+p.C+p.base i)*p.term i [z+p.C]-p.step i*p.term i [z+p.C]) := by
    rw [chord,sub_zero,zero_add,F,F,← sub_eq_add_neg,phi,phi,dd,dd,← mul_assoc,← mul_assoc,
      mul_sum,mul_sum,← sum_add_distrib,Finset.sum_div,mul_sum]
    exact sum_congr rfl fun i _ => p.share i h
  rw [e]
  clear e
  induction n with
  | zero =>
    rw [sum_range_one,show p.base 0 = p.a by simp [base],p.atom_zero (p.right h)]
  | succ n ih =>
    rw [sum_range_succ,ih,p.tandem_step n (p.right h)]
    ring

end Data

#print axioms Data.tandem
#print axioms Data.roll
#print axioms Data.share
#print axioms Data.telescoping
end Erdos1020.Slice.Traces.Peak.Nodes
