import Erdos1020General.PencilAverage

/-! Interpolation tools for the affine matrix tests and the cubic price. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def Line (f : ℝ → ℝ) : Prop := ∀ z, f z = (1-z)*f 0 + z*f 1
def Quad (f : ℝ → ℝ) : Prop := ∃ a b c, ∀ z, f z = a+b*z+c*z^2
def Cubic (f : ℝ → ℝ) : Prop := ∃ a b c d, ∀ z, f z = a+b*z+c*z^2+d*z^3

variable {f g : ℝ → ℝ} {z : ℝ}

theorem Line.const (u : ℝ) : Line (fun _ => u) := fun z => by ring
theorem Line.coord : Line (fun u => u) := fun z => by ring
theorem Line.add (p : Line f) (q : Line g) : Line (fun u => f u + g u) :=
  fun z => by dsimp only; rw [p z,q z]; ring
theorem Line.sub (p : Line f) (q : Line g) : Line (fun u => f u - g u) :=
  fun z => by dsimp only; rw [p z,q z]; ring
theorem Line.left (p : Line f) (a : ℝ) : Line (fun u => a*f u) :=
  fun z => by dsimp only; rw [p z]; ring
theorem Line.right (p : Line f) (a : ℝ) : Line (fun u => f u*a) :=
  fun z => by dsimp only; rw [p z]; ring
theorem Line.div (p : Line f) (a : ℝ) : Line (fun u => f u/a) :=
  fun z => by dsimp only; rw [p z]; ring
theorem Line.neg (p : Line f) : Line (fun u => -f u) :=
  fun z => by dsimp only; rw [p z]; ring

theorem Line.nonneg (p : Line f) (a : 0 ≤ f 0) (b : 0 ≤ f 1) (u : 0 ≤ z) (v : z ≤ 1) :
    0 ≤ f z := by
  rw [p z]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr v) a) (mul_nonneg u b)

theorem Line.pos (p : Line f) (a : 0 < f 0) (b : 0 < f 1) (u : 0 ≤ z) (v : z ≤ 1) :
    0 < f z := by
  rcases u.eq_or_lt with h|h
  · rwa [← h]
  rw [p z]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr v) a.le) (mul_pos h b)

theorem Line.mul (p : Line f) (q : Line g) : Quad (fun u => f u*g u) := by
  refine ⟨f 0*g 0,f 0*(g 1-g 0)+g 0*(f 1-f 0),(f 1-f 0)*(g 1-g 0),fun z => ?_⟩
  dsimp only
  rw [p z,q z]
  ring

theorem Line.quad (p : Line f) : Quad f := by
  simpa only [mul_one] using p.mul (Line.const 1)

theorem Quad.add (p : Quad f) (q : Quad g) : Quad (fun u => f u+g u) := by
  obtain ⟨a,b,c,h⟩ := p
  obtain ⟨x,y,t,k⟩ := q
  exact ⟨a+x,b+y,c+t,fun z => by dsimp only; rw [h z,k z]; ring⟩

theorem Quad.sub (p : Quad f) (q : Quad g) : Quad (fun u => f u-g u) := by
  obtain ⟨a,b,c,h⟩ := p
  obtain ⟨x,y,t,k⟩ := q
  exact ⟨a-x,b-y,c-t,fun z => by dsimp only; rw [h z,k z]; ring⟩

theorem Quad.left (p : Quad f) (v : ℝ) : Quad (fun u => v*f u) := by
  obtain ⟨a,b,c,h⟩ := p
  exact ⟨v*a,v*b,v*c,fun z => by dsimp only; rw [h z]; ring⟩

theorem Quad.div (p : Quad f) (v : ℝ) : Quad (fun u => f u/v) := by
  obtain ⟨a,b,c,h⟩ := p
  exact ⟨a/v,b/v,c/v,fun z => by dsimp only; rw [h z]; ring⟩

theorem Line.times (p : Line f) (q : Quad g) : Cubic (fun u => f u*g u) := by
  obtain ⟨a,b,c,h⟩ := q
  exact ⟨f 0*a,f 0*b+(f 1-f 0)*a,f 0*c+(f 1-f 0)*b,(f 1-f 0)*c,fun z => by
    dsimp only
    rw [p z,h z]; ring⟩

theorem Quad.times (p : Quad f) (q : Line g) : Cubic (fun u => f u*g u) := by
  simpa only [mul_comm] using q.times p

theorem Quad.cubic (p : Quad f) : Cubic f := by
  simpa only [one_mul] using (Line.const 1).times p

theorem Cubic.add (p : Cubic f) (q : Cubic g) : Cubic (fun u => f u+g u) := by
  obtain ⟨a,b,c,d,h⟩ := p
  obtain ⟨x,y,t,w,k⟩ := q
  exact ⟨a+x,b+y,c+t,d+w,fun z => by dsimp only; rw [h z,k z]; ring⟩

theorem Cubic.sub (p : Cubic f) (q : Cubic g) : Cubic (fun u => f u-g u) := by
  obtain ⟨a,b,c,d,h⟩ := p
  obtain ⟨x,y,t,w,k⟩ := q
  exact ⟨a-x,b-y,c-t,d-w,fun z => by dsimp only; rw [h z,k z]; ring⟩

#print axioms Line.pos
#print axioms Line.times
#print axioms Quad.times
#print axioms Cubic.sub
end Erdos1020.Slice.Traces.Pencil
