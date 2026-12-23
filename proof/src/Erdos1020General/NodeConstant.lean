import Erdos1020General.NodeRoll

/-! Price of the centred two-node law and a supporting line at every argument of the rational price. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

theorem eta_eq (n : ℕ) : p.eta n = p.step n*p.term n [p.C] := by
  induction n with
  | zero =>
    have t := p.tandem 0 0
    rw [zero_add (p.C),zero_sub,← sub_eq_neg_add] at t
    rw [eta,prod_range_one,t,p.term_zero,show p.term 0 [] = 1 by rw [term],
      show p.base 0 = p.a by simp [base],← div_eq_mul_one_div]
  | succ n ih =>
    have t := p.tandem (n+1) 0
    rw [zero_add (p.C),zero_sub,← sub_eq_neg_add] at t
    unfold eta at ih ⊢
    rw [prod_range_succ,ih,t,p.atom_succ n p.C]
    ring

theorem eta_pos (n : ℕ) : 0 ≤ p.eta n := by
  rw [eta_eq]
  exact mul_nonneg (p.sp _).le (p.nonneg _ (by simp [p.safe p.cp.le]))

theorem constant (n : ℕ) (h : 0 ≤ z) :
    1-p.eta n ≤ p.tau * (p.H n z 0+p.j*p.v*p.A n z) := by
  have t : p.H n z 0+p.j*p.v*p.A n z = p.chord n z 0 := by
    rw [H,← p.c_d]
    ring
  have a := (Major.unit p).more (p.safe p.cp.le) (le_add_of_nonneg_left h)
  have f := a.terms n
  rw [one_mul,one_mul] at f
  rw [t,p.telescoping n h,p.eta_eq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left f (p.sp _).le) _

theorem support (n : ℕ) (hx : p.Safe x) (hy : p.Safe y) :
    p.phi n x-p.dd n [x,x]*(y-x) ≤ p.phi n y := by
  have k := p.diff_dd n hx hy []
  have f := p.difference n [x] [] hx hy (by simp [hx])
  simp only [List.cons_append,List.nil_append] at f
  have u := mul_nonneg (sq_nonneg (y-x)) (p.dd_pos n
    (xs := [x,x,y]) (by simp [hx,hy])).le
  rw [phi,phi]
  linarith only [k,congrArg ((y-x) * ·) f,u]

end Data

#print axioms Data.eta_eq
#print axioms Data.constant
#print axioms Data.support
end Erdos1020.Slice.Traces.Peak.Nodes
