import Erdos1020General.OuterMixedMax
import Erdos1020General.OuterTree

/-! Assemble the proof at each integer pair from a checked tree of boxes. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

def Checked (r : ℕ) :=
  ∃ (i j : ℕ) (z : Tree), 3 ≤ i ∧ Cuts i j r ∧ verifyBox i j box z = true

theorem finish (h : ∀ r, 3 ≤ r → Checked r) : Finish := by
  intro m r v k
  obtain ⟨i,j,z,hi,cuts,t⟩ := h r k.hr
  have localBox : ∀ (u : Ticket), (axis i j u.e.d).code = true → inputs u.e = true →
      Fits u.e.b.read v → Boxed i m r u.e.d.read u.e.b.read u.e.w.read v := by
    intro u y e f
    have a := prepared e
    exact ⟨span hi k.hm cuts y,a.t,a.j,k,f⟩
  constructor
  · obtain ⟨u,y,e,f,_⟩ := dispatch t k (le_refl 0)
    exact (localBox u y e f).Q
  intro l n a ha
  have hr := k.hr
  have room := ha.shape.room
  have q : 0 ≤ a.V r := variance_pos (by omega) (by omega) _
  obtain ⟨u,y,e,f,b⟩ := dispatch t k q
  have p := localBox u y e f
  have st := prepared e
  have e' := e
  rw [inputs,Bool.and_eq_true] at e'
  have h : Loaded i m r u.e.d.read u.e.b.read u.e.w.read v a (values u.e.q) u.e.y.read :=
    ⟨p,st,ha,b,floor_ok p ha e'.2 b.1⟩
  exact h.exclude (offers st.t.last u.pass)

end Test

#print axioms Test.finish
end Erdos1020.Slice.Traces.Outer
