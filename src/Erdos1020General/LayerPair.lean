import Erdos1020General.LayerShape

/-! The two-role block. An exact determinant bound gives 13/16,
slightly strengthening the bound sqrt(2/3) in Appendix D. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ} {a b c h z : ℝ}

theorem two_square (p : 0 < a-c) (d : 0 ≤ a*b-c*(a+b)) (u v : ℝ) :
    c*(u+v)^2 ≤ a*u^2+b*v^2 := by
  apply le_of_mul_le_mul_left _ p
  linarith only [sq_nonneg ((a-c)*u-c*v),mul_nonneg d (sq_nonneg v)]

def diagA (h : ℝ) := (13/16:ℝ)^2-(5/16)^2/h
def diagB (w : ℝ) := (13/16:ℝ)^2*w-(5/16)^2
def crossC (h : ℝ) := (4*h-1)/16
def pairH (z : ℝ) := (2*z+6)/(2*z+3)
def pairD (z : ℝ) := (2*z+5)/(2*z+2)

theorem diag_pos (hz : 0 ≤ z) : 0 < diagA (pairH z) - crossC (pairH z) := by
  have eq : diagA (pairH z) - crossC (pairH z) =
      3*(128*z^2+498*z+267)/(512*(z+3)*(2*z+3)) := by
    unfold diagA pairH crossC
    field_simp
    ring
  rw [eq]
  positivity

theorem det_pos (hz : 0 ≤ z) :
    let a := diagA (pairH z)
    let b := diagB (pairD z)
    let c := crossC (pairH z)
    0 ≤ a*b-c*(a+b) := by
  dsimp only
  refine le_trans (b := 9*(6144*z^3+34048*z^2+45954*z+643)/
    (262144*(z+1)*(z+3)*(2*z+3))) (by positivity) (le_of_eq ?_)
  unfold diagA diagB crossC pairH pairD
  field_simp
  ring

theorem pair_square (hp : 0 < h) (w u v : ℝ)
    (test : crossC h * (u+v)^2 ≤ diagA h * u^2 + diagB w * v^2) :
    blend (1/2) (h*(blend (1/2) u v - 5/16*u/h)^2)
      ((blend (1/2) u v - 5/16*v)^2) ≤ (13/16:ℝ)^2*blend (1/2) (u^2) (w*v^2) := by
  unfold crossC diagA diagB at test
  unfold blend
  apply le_of_mul_le_mul_left _ hp
  have d := mul_le_mul_of_nonneg_left test hp.le
  field_simp at d ⊢
  linarith only [d]

theorem Size.first_block (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (u v : ℝ) :
    blend b ((1+shift m t)*(blend b u v - damp m*u/(1+shift m t))^2)
      ((blend b u v - damp m*v)^2) ≤
      allowance m^2 * blend b (u^2) (lower m t*v^2) := by
  by_cases eq : m = 2
  · rw [two eq,eq]
    let z := (t:ℝ)-2
    have hz : 0 ≤ z := sub_nonneg.mpr s.data.2.1
    have e : (t:ℝ) = z+2 := by unfold z; ring
    have l : 1+shift 2 t = pairH z := by
      rw [shift,pairH,e]
      push_cast
      rw [show 2*(z+2)-1 = 2*z+3 by ring]
      field_simp
      ring
    have r : lower 2 t = pairD z := by
      rw [lower,pairD,e]
      push_cast
      rw [show z+2-1 = z+1 by ring]
      field_simp
      ring
    rw [l,r]
    exact pair_square (by unfold pairH; positivity) _ _ _ (two_square (diag_pos hz) (det_pos hz) u v)
  have hm : 3 ≤ m := by have := s.hm; omega
  obtain ⟨g,y,w⟩ := s.shift_range hm
  rw [damp_eq hm,show 1/2*u/(1+shift m t) = u/(2*(1+shift m t)) by
    field_simp,show 1/2*v = v/2 by ring]
  exact first hm hb bb g y w u v

#print axioms diag_pos
#print axioms det_pos
#print axioms Size.first_block
end Erdos1020.Slice.TwoLayer
