import Erdos1020General.NodeUniform
import Erdos1020General.NodeConstant

/-! The two successive divided differences that control the exact cubic remainder. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

def D (q : ℝ) := (q+p.d)*(q-p.C)
def P (n : ℕ) (z q : ℝ) := p.dd n [z-p.d,z+p.C,z+q]
def J (n : ℕ) (z q : ℝ) :=
  p.dd n [z-p.d,z+p.C,z+p.C,z+q] +
    (p.theta z+p.d)*p.dd n [z-p.d,z-p.d,z+p.C,z+p.C,z+q]

variable {q : ℝ}

theorem J_ge (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) :
    p.T n z ≤ (z+q+p.a)*p.J n z q := by
  have t := p.advance n (xs := [z-p.d,z+p.C,z+p.C])
    (by simp [p.left h,p.right h]) (p.safe e)
  have f := p.advance n (xs := [z-p.d,z-p.d,z+p.C,z+p.C])
    (by simp [p.left h,p.right h]) (p.safe e)
  rw [T,R,J,mul_add,mul_left_comm (z+q+p.a) (p.theta z+p.d)]
  exact add_le_add t (mul_le_mul_of_nonneg_left f (add_nonneg (p.th h) p.dp.le))

theorem jp' (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) : 0 < p.J n z q :=
  pos_of_mul_pos_right ((p.Tpos n h).trans_le (p.J_ge n h e)) (p.safe e).le

theorem jump3 (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) :
    p.P n z q + (p.theta z+p.d)*p.dd n [z-p.d,z-p.d,z+p.C,z+q] =
      p.T n z+(p.C-q)*p.J n z q := by
  have t := p.difference n [z-p.d,z+p.C] [] (p.right h) (p.safe e)
    (by simp [p.left h,p.right h])
  have u := p.difference n [z-p.d,z-p.d,z+p.C] [] (p.right h) (p.safe e)
    (by simp [p.left h,p.right h])
  simp only [List.cons_append,List.nil_append] at t u
  rw [P,T,R,J]
  linarith only [t,congrArg ((p.theta z+p.d) * ·) u]

theorem P_le (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) :
    p.P n z q ≤ p.T n z+(p.C-q)*p.J n z q := by
  rw [← p.jump3 n h e]
  exact le_add_of_nonneg_right (mul_nonneg (add_nonneg (p.th h) p.dp.le)
    (p.dd_pos n (by simp [p.left h,p.right h,p.safe e])).le)

theorem jump2 (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) :
    p.Q n z + (p.theta z-q)*p.P n z q =
      p.A n z-q*p.T n z+p.D q*p.J n z q := by
  have l := p.left h
  have r := p.right h
  have t := p.difference n [z-p.d] [z+p.C] l (p.safe e) (by simp [l,r])
  simp only [List.cons_append,List.nil_append] at t
  have s := p.exchange n [z-p.d] [] (p.safe e) r (by simp [l])
  have b := p.exchange n [z-p.d,z-p.d] [] (p.safe e) r (by simp [l])
  simp only [List.cons_append,List.nil_append] at s b
  rw [s,b] at t
  rw [A,L,D,P]
  have g := p.jump3 n h e
  rw [P] at g
  linarith only [congrArg ((p.theta z+p.d)*·) t,congrArg ((q+p.d)*·) g]

end Data

#print axioms Data.J_ge
#print axioms Data.jump3
#print axioms Data.jump2
end Erdos1020.Slice.Traces.Peak.Nodes
