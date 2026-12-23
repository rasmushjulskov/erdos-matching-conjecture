import Erdos1020General.NodeHermite

/-! The signed interpolation error, expressed only at the two nodes and the actual jump. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

variable {q : ℝ}

theorem line_start (n : ℕ) (h : 0 ≤ z) :
    (p.theta z+p.d)*p.kl n z = (p.theta z+p.d)*p.Q n z+
      p.B*(p.A n z-p.Q n z+p.d*p.T n z) := by
  have t := p.jump_l n h
  have w : p.A n z = p.Q n z+(p.theta z+p.d)*p.both n z-p.d*p.T n z := rfl
  rw [w]
  linarith only [congrArg ((p.theta z+p.d)*·) t]

theorem cubic_shift (n : ℕ) (h : 0 ≤ z) (q c : ℝ) :
    p.H n z q+(q-c)*p.linear n z q-(p.H n z c+p.line n z c*(q-c)) =
      -3*p.T n z*p.D q*(q-c) -
        (p.A n z+p.κ*p.T n z-p.beta n z-(2*q+c)*p.T n z)*(q-c)^2 := by
  rw [H,H,p.chord_affine n h,p.chord_affine n h,linear,slopeH,D,line,neg_mul,
    p.line_start n h,p.beta_mid n h,B,κ]
  ring

theorem error_id (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) (c : ℝ) :
    (p.theta z-c)*p.phi n (z+q) - (p.H n z c+p.line n z c*(q-c)) =
      p.J n z q*p.D q^2+(p.P n z q-3*p.T n z)*p.D q*(q-c)-
        (p.A n z+p.κ*p.T n z-p.beta n z-(2*q+c)*p.T n z)*(q-c)^2 := by
  linarith only [p.exact_remainder n h e,p.cubic_shift n h q c,
    congrArg ((q-c)*·) (p.interpolate n h e)]

def linH (n : ℕ) (z : ℝ) := p.slopeH n z-p.κ*p.A n z+p.j*p.v*p.T n z

theorem expand_H (n : ℕ) (h : 0 ≤ z) (c : ℝ) :
    p.H n z c = p.H n z 0+p.linH n z*c +
      (p.A n z+p.κ*p.T n z)*c^2-p.T n z*c^3 := by
  rw [H,H,p.chord_affine n h,p.chord_affine n h,linH,κ,← p.c_d]
  ring

end Data

#print axioms Data.cubic_shift
#print axioms Data.error_id
#print axioms Data.expand_H
end Erdos1020.Slice.Traces.Peak.Nodes
