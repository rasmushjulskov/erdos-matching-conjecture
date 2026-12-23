import Erdos1020General.NodeRemainder

/-! Exact identities for the cubic and its affine component without evaluating the price at an unperturbed jump. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

variable {q : ℝ}

def linear (n : ℕ) (z q : ℝ) := p.phi n (z-p.d)-(q+p.d)*p.Q n z
def slopeH (n : ℕ) (z : ℝ) := -p.phi n (z-p.d)-(p.theta z-p.C)*p.Q n z

theorem interpolate (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) :
    p.phi n (z+q) = p.linear n z q+p.D q*p.P n z q := by
  have t := p.difference n [z-p.d] [] (p.right h) (p.safe e) (by simp [p.left h])
  have w := p.diff_dd n (p.left h) (p.safe e) []
  simp only [List.cons_append,List.nil_append] at t
  rw [linear,D,P,Q,phi,phi]
  linarith only [w,congrArg ((q+p.d)*·) t]

theorem chord_affine (n : ℕ) (h : 0 ≤ z) (q : ℝ) :
    p.chord n z q = (p.theta z+p.d)*p.phi n (z-p.d)+(q+p.d)*p.slopeH n z := by
  have w := p.slope n h
  rw [B] at w
  rw [chord,F,F,← sub_eq_add_neg,div_eq_iff p.bp.ne',slopeH,B]
  linarith only [congrArg (fun x => (q+p.d)*(p.theta z-p.C)*x) w]

theorem chord_value (n : ℕ) (h : 0 ≤ z) (q : ℝ) :
    (p.theta z-q)*p.linear n z q = p.chord n z q+p.D q*p.Q n z := by
  rw [p.chord_affine n h,linear,slopeH,D]
  ring

theorem exact_remainder (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) :
    (p.theta z-q)*p.phi n (z+q) = p.H n z q+p.J n z q*p.D q^2 := by
  rw [p.interpolate n h e,mul_add,p.chord_value n h]
  change _ = p.chord n z q+p.D q*(p.A n z-q*p.T n z)+p.J n z q*p.D q^2
  linarith only [congrArg (p.D q * ·) (p.jump2 n h e)]

theorem beta_mid (n : ℕ) (h : 0 ≤ z) :
    p.beta n z = 2*p.A n z-p.κ*p.T n z-p.Q n z := by
  have t := p.jump_lr n h
  have u := p.jump_r n h
  have b := p.beta_diff n h
  have w : p.A n z = p.Q n z+(p.theta z+p.d)*p.both n z-p.d*p.T n z := rfl
  have s : p.T n z = p.R n z+(p.theta z+p.d)*p.twicePair n z := rfl
  rw [B] at t u
  rw [κ]
  linarith only [w,b,u,congrArg ((p.theta z+p.d)*·) t,congrArg ((p.C+p.d)*·) s]

end Data

#print axioms Data.interpolate
#print axioms Data.chord_affine
#print axioms Data.exact_remainder
#print axioms Data.beta_mid
end Erdos1020.Slice.Traces.Peak.Nodes
