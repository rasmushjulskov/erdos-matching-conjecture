import Erdos1020General.NodePerturb

/-! Control the second difference at a third argument even when the unperturbed jump is outside the domain. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

variable {q : ℝ}

theorem P_pos (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) : 0 < p.P n z q :=
  p.dd_pos _ (by simp [p.left h,p.right h,p.safe e])

theorem left2 (n : ℕ) (a : 0-p.d ≤ x) (b : 0-p.d ≤ y) :
    p.dd n [x,y] ≤ p.kl n 0 := by
  have t := p.left (le_refl (0:ℝ))
  simpa only [one_mul,kl] using (((Major.unit p).more t b).more t a).sum n

theorem BP (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) :
    p.B*p.P n z q ≤ p.kl n 0 := by
  have t := p.diff_dd n (p.left h) (p.right h) [z+q]
  rw [P,← p.width z,t]
  apply le_trans (sub_le_self _ (p.dd_pos n (by simp [p.right h,p.safe e])).le)
  exact p.left2 n (sub_le_sub_right h p.d) ((sub_le_self _ p.dp.le).trans e)

theorem zP (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) :
    z*p.P n z q ≤ p.kl n 0 := by
  have u := p.left (le_refl (0:ℝ))
  have r := p.right h
  have l := p.left h
  have a : 0-p.d ≤ z+q := (sub_le_self _ p.dp.le).trans e
  have t := (((Major.unit p).more u a).more r le_rfl).more l le_rfl
  have f : p.P n z q ≤ p.dd n [z-p.d,z+p.C,0-p.d] := by
    simpa only [one_mul,P] using t.sum n
  apply (mul_le_mul_of_nonneg_left f h).trans
  have g : p.dd n [z-p.d,z+p.C,0-p.d] = p.dd n [0-p.d,z-p.d,z+p.C] :=
    p.front n [z-p.d,z+p.C] [] u (by simp [l,r])
  have k := p.diff_dd n u l [z+p.C]
  rw [show z-p.d-(0-p.d) = z by ring] at k
  rw [g,k]
  apply le_trans (sub_le_self _ (p.dd_pos n (by simp [l,r])).le)
  exact p.left2 n le_rfl ((sub_le_self _ p.dp.le).trans (add_nonneg h p.cp.le))

theorem away (n : ℕ) (h : 0 ≤ z) (e : 0 ≤ z+q) :
    (p.C-q)*p.P n z q ≤ 2*p.kl n 0 := by
  have t : p.C-q ≤ p.B+z := by rw [B]; linarith only [e,p.dp]
  apply (mul_le_mul_of_nonneg_right t (p.P_pos n h e).le).trans
  linarith only [p.BP n h e,p.zP n h e]

end Data

#print axioms Data.BP
#print axioms Data.zP
#print axioms Data.away
end Erdos1020.Slice.Traces.Peak.Nodes
