import Erdos1020General.ParamInputs

/-! At rank three the scalar inputs are explicit rational functions of the
matching parameter. No interval or lower bound beyond `2 ≤ m` is used. -/

namespace Erdos1020.RankThree
open Slice.Parameters Finset

variable {m : ℕ}

noncomputable def topH (M : ℝ) := 23*M^2+21*M+4
noncomputable def topJ (M : ℝ) := 23*M^2-25*M+6

theorem inputs (hm : 2 ≤ m) :
    (exactInputs m 3).x = 1/(m:ℝ) ∧ (exactInputs m 3).y = 1/3 ∧
    (exactInputs m 3).b = (8*(m:ℝ)^2+12*m+4)/topH m ∧
    (exactInputs m 3).B = (8*(m:ℝ)^2-4*m)/topJ m ∧
    (exactInputs m 3).change/(1-(exactInputs m 3).x*(exactInputs m 3).y) =
      12*(m:ℝ)*(9*(m:ℝ)^2+m-2)/(topH m*topJ m) := by
  have M : (2:ℝ) ≤ m := by exact_mod_cast hm
  have H : 0 < topH m := by unfold topH; positivity
  have J : 0 < topJ m := by unfold topJ; nlinarith
  have p0 : (0:ℝ) < m := by linarith
  have p1 : (0:ℝ) < 3*m+1 := by linarith
  have p2 : (0:ℝ) < 3*m+2 := by linarith
  have p3 : (0:ℝ) < 2*m+1 := by linarith
  obtain ⟨A,hA⟩ : ∃ A : ℝ, A = 3*m-1 := ⟨_,rfl⟩
  obtain ⟨C,hC⟩ : ∃ C : ℝ, C = 3*m-2 := ⟨_,rfl⟩
  have p4 : 0 < A := by linarith
  have p5 : 0 < C := by linarith
  have p6 : (0:ℝ) < m-1 := by linarith
  have p7 : (0:ℝ) < m+1 := by linarith
  have e0 : reciprocal 3 = 1/3 := by norm_num [reciprocal]
  have d : varyingRows (1/(m:ℝ)) 3 = 4*(m+1)*(2*m+1)/(3*(3*m+1)*(3*m+2)) := by
    simp only [varyingRows,prod_range_succ,prod_range_zero]
    push_cast
    have a : (3:ℝ)+1*(1/m) = (3*m+1)/m := by field_simp
    have b : (3:ℝ)+2*(1/m) = (3*m+2)/m := by field_simp
    rw [a,b]
    field_simp
    ring
  have s1 : step (1/(m:ℝ)) 3 1 = (m:ℝ)^2/((2*m+1)*C) := by
    have a : (3:ℝ)+1*(1/m)-1 = (2*m+1)/m := by field_simp; ring
    have b : (3:ℝ)+1*(1/m)-3*(1/m) = C/m := by rw [hC]; field_simp; ring
    simp only [step]; push_cast; rw [a,b]; field_simp
  have s2 : step (1/(m:ℝ)) 3 2 = (m:ℝ)^2/((m+1)*A) := by
    have a : (3:ℝ)+2*(1/m)-1 = 2*(m+1)/m := by field_simp; ring
    have b : (3:ℝ)+2*(1/m)-3*(1/m) = A/m := by rw [hA]; field_simp; ring
    simp only [step]; push_cast; rw [a,b]; field_simp
  have s0 : step (1/(m:ℝ)) 3 0 = 0 := by simp [step]
  have q : quotient (1/(m:ℝ)) 3 3 =
      (m:ℝ)^2*(9*m^2+m-2)/((m+1)*(2*m+1)*C*A) := by
    simp only [quotient,s0,s1,s2]
    field_simp
    simp only [hA,hC]; ring
  have nH := H.ne'
  have nJ := J.ne'
  have q' : 1+(1/(m:ℝ))^2*quotient (1/(m:ℝ)) 3 3 =
      m*(2*m-1)*(3*m+1)*(3*m+2)/((m+1)*(2*m+1)*C*A) := by
    rw [q]; field_simp; simp only [hA,hC]; ring
  have D : varyingRows (1/(m:ℝ)) 3*(1+(1/(m:ℝ))^2*quotient (1/(m:ℝ)) 3 3) =
      4*m*(2*m-1)/(3*C*A) := by
    rw [d,q']; field_simp
  have u : den (1/3) (varyingRows (1/(m:ℝ)) 3) = topH m/(3*(3*m+1)*(3*m+2)) := by
    rw [d]; unfold den topH; field_simp; ring
  have v : den (1/3) (varyingRows (1/(m:ℝ)) 3*(1+(1/(m:ℝ))^2*quotient (1/(m:ℝ)) 3 3)) =
      topJ m/(3*C*A) := by
    rw [D]; unfold den topJ; field_simp; simp only [hA,hC]; ring
  have g0 : (1:ℝ)-1/m*(1/3) ≠ 0 := by
    have : (1:ℝ)-1/m*(1/3) = A/(3*m) := by rw [hA]; field_simp
    rw [this]; positivity
  rw [← lineX_eq hm (by norm_num : 3 ≤ 3)]
  have rm : reciprocal m = 1/(m:ℝ) := rfl
  refine ⟨rfl,e0,?_,?_,?_⟩
  · simp only [lineX,join,pairAtX,pack,e0,rm,weight,u]
    rw [d]; field_simp; ring
  · simp only [lineX,join,pairAtX,pack,e0,rm,weight,v]
    rw [D]; field_simp; ring
  · simp only [lineX,join,pairAtX,pack,e0,rm,u,v]
    rw [mul_assoc,mul_div_assoc,mul_div_cancel_left₀ _ g0,d,q]
    field_simp
    ring

#print axioms inputs
end Erdos1020.RankThree
