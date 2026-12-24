import Erdos1020General.Outer33MixedMax
import Erdos1020General.Outer33Tree

/-! Assemble the proof at each integer pair from a checked tree of boxes. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.From33
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
def box : Slab Wire :=
  ⟨exact 1 25,exact 1401 10000,rounded 0,rounded 100000000,rounded 0,rounded 0⟩

variable {i j : ℕ} {v : Report} {V : ℝ}

theorem dispatch {z : Tree} (t : verifyBox i j box z = true) (h : Budget m r v)
    (top : v.w ≤ 1401/10000) (s : 0 ≤ V) : Assigned i j r v V := by
  have p := mul_pos (Rpos h.hr) (lt_trans (by norm_num) h.window)
  apply assigned p.le t
  · have x : box.read.L = 1/25 := by change ((1:ℕ):ℝ) / ((25:ℕ):ℝ) = _; norm_num
    have y : box.read.W = 1401/10000 := by
      change ((1401:ℕ):ℝ) / ((10000:ℕ):ℝ) = _; norm_num
    have a : box.read.s = 0 := by change ((0:ℕ):ℝ)/((100000000:ℕ):ℝ) = _; norm_num
    have b : box.read.S = 1 := by change ((100000000:ℕ):ℝ)/((100000000:ℕ):ℝ) = _; norm_num
    rw [Fits,x,y,a,b]
    exact ⟨h.window.le,top,h.fees.2.2⟩
  · have a : box.read.lo = 0 := by change ((0:ℕ):ℝ)/((100000000:ℕ):ℝ) = _; norm_num
    have b : box.read.hi = 0 := a
    rw [RangeAt,a,zero_mul]
    exact ⟨s,Or.inl b⟩

def Finish : Prop :=
  ∀ {m r : ℕ} (v : Report), Budget m r v → 5 ≤ r → v.w ≤ 1401/10000 → 0 < v.Q ∧
    ∀ {l n : ℕ} (b : Experiment l n), Observed m r v b → False

def Checked (r : ℕ) :=
  ∃ (i j : ℕ) (z : Tree), 3 ≤ i ∧ Cuts i j r ∧ verifyBox i j box z = true

theorem finish (h : ∀ r, 5 ≤ r → Checked r) : Finish := by
  intro m r v k h5 top
  obtain ⟨i,j,z,hi,cuts,t⟩ := h r h5
  have localBox : ∀ (u : Ticket), (axis i j u.e.d).code = true → inputs u.e = true →
      Fits u.e.b.read v → Boxed i m r u.e.d.read u.e.b.read u.e.w.read v := by
    intro u y e f
    have a := prepared e
    exact ⟨span hi k.hm cuts y,a.t,a.j,k,f⟩
  constructor
  · obtain ⟨u,y,e,f,_⟩ := dispatch t k top (le_refl 0)
    exact (localBox u y e f).Q
  intro l n a ha
  have hr := k.hr
  have room := ha.shape.room
  have q : 0 ≤ a.V r := variance_pos (by omega) (by omega) _
  obtain ⟨u,y,e,f,b⟩ := dispatch t k top q
  have p := localBox u y e f
  have st := prepared e
  have e' := e
  rw [inputs,Bool.and_eq_true] at e'
  have h : Loaded i m r u.e.d.read u.e.b.read u.e.w.read v a (values u.e.q) u.e.y.read :=
    ⟨p,st,ha,b,floor_ok p ha e'.2 b.1⟩
  exact h.exclude (offers st.t.last u.pass)

#print axioms dispatch
#print axioms finish
end Erdos1020.Slice.Traces.Outer.Test.From33
