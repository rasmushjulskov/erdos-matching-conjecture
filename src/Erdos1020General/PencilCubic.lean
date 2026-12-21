import Erdos1020General.PencilAffine

/-! Recover the cubic from four values and test it on two closed halves. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def blend3 (a b c d z : ℝ) :=
  a*(1-z)^3 + 3*b*z*(1-z)^2 + 3*c*z^2*(1-z) + d*z^3

def coefficients (a b c d : ℝ) :=
  let i := 27*b-8*a-d
  let j := 27*c-a-8*d
  let u := (2*i-j)/18
  let v := (2*j-i)/18
  (a,(a+u)/2,(a+2*u+v)/4,(a+3*(u+v)+d)/8,(d+2*v+u)/4,(d+v)/2,d)

def passes (a b c d : ℝ) : Prop :=
  let (p,q,s,t,u,v,w) := coefficients a b c d
  0 < p ∧ 0 < q ∧ 0 < s ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧ 0 < w

theorem blend3_pos {a b c d z : ℝ} (p : 0 < a) (q : 0 < b) (s : 0 < c) (t : 0 < d)
    (u : 0 ≤ z) (v : z ≤ 1) : 0 < blend3 a b c d z := by
  rcases u.eq_or_lt with rfl|u
  · simpa [blend3] using p
  have e := sub_nonneg.mpr v
  unfold blend3
  positivity

theorem Cubic.halves {f : ℝ → ℝ} (h : Cubic f) (z : ℝ) :
    let (a,b,c,d,e,g,i) := coefficients (f 0) (f (1/3)) (f (2/3)) (f 1)
    f z = blend3 a b c d (2*z) ∧ f z = blend3 d e g i (2*z-1) := by
  obtain ⟨a,b,c,d,p⟩ := h
  simp only [p,coefficients,blend3]
  constructor <;> ring

theorem Cubic.pos {f : ℝ → ℝ} (h : Cubic f) {z : ℝ} (u : 0 ≤ z) (v : z ≤ 1)
    (p : passes (f 0) (f (1/3)) (f (2/3)) (f 1)) : 0 < f z := by
  have d := h.halves z
  unfold passes at p
  generalize coefficients (f 0) (f (1/3)) (f (2/3)) (f 1) = c at p d
  rcases c with ⟨a,b,c,d',e,g,i⟩
  obtain ⟨w,x,y,t,h₁,h₂,h₃⟩ := p
  obtain ⟨l,r⟩ := d
  rcases le_total (2*z) 1 with ll|rr
  · rw [l]
    exact blend3_pos w x y t (by linarith) ll
  rw [r]
  exact blend3_pos t h₁ h₂ h₃ (by linarith) (by linarith)

#print axioms blend3_pos
#print axioms Cubic.halves
#print axioms Cubic.pos
end Erdos1020.Slice.Traces.Pencil
