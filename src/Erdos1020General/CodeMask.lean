import Erdos1020General.CodePolynomial

/-! Check unions and products of sets of occurring monomials. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

/-- A mask names a collection of monomials. Slot zero is the constant. -/
structure Basis where
  col : ℕ → Column
  nil : col 0 = []

namespace Basis
variable {D : Basis} {a b c d t : ℕ} {u w : Column}

def Has (D : Basis) (a : ℕ) (u : Column) :=
  ∃ i, a.testBit i = true ∧ u.Perm (D.col i)

theorem one_iff : D.Has 1 u ↔ u = [] := by
  simp [Has,Nat.testBit_one_eq_true_iff_self_eq_zero,D.nil]

theorem single_iff : D.Has (2^i) u ↔ u.Perm (D.col i) := by
  simp only [Has,Nat.testBit_two_pow,decide_eq_true_eq]
  simp

theorem union_iff : D.Has (a ||| b) u ↔ D.Has a u ∨ D.Has b u := by
  simp only [Has,Nat.testBit_or,Bool.or_eq_true,or_and_right,exists_or]

theorem Has.weaken (e : D.Has a u) (h : a &&& b = a) : D.Has b u := by
  obtain ⟨i,p,q⟩ := e
  have v := congrArg (fun t : ℕ => t.testBit i) h
  simp only [Nat.testBit_and,p,Bool.true_and] at v
  exact ⟨i,v,q⟩

def Times (D : Basis) (a b c : ℕ) :=
  ∀ ⦃u w : Column⦄, D.Has a u → D.Has b w → D.Has c (u ++ w)

theorem Times.pair (h : (D.col i ++ D.col j).Perm (D.col k)) :
    D.Times (2^i) (2^j) (2^k) := by
  intro u w l r
  exact single_iff.mpr (((single_iff.mp l).append (single_iff.mp r)).trans h)

theorem Times.flip (h : D.Times a b c) : D.Times b a c := by
  intro u w l r
  obtain ⟨i,p,q⟩ := h r l
  exact ⟨i,p,List.perm_append_comm.trans q⟩

theorem Times.left (h : D.Times a t c) (g : D.Times b t d) :
    D.Times (a ||| b) t (c ||| d) := by
  intro u w l r
  apply union_iff.mpr
  rcases union_iff.mp l with e|e
  · exact Or.inl (h e r)
  exact Or.inr (g e r)

theorem Times.right (h : D.Times t a c) (g : D.Times t b d) :
    D.Times t (a ||| b) (c ||| d) := (h.flip.left g.flip).flip

theorem Times.unit (a : ℕ) : D.Times 1 a a := by
  intro u w l r
  rw [one_iff.mp l,List.nil_append]
  exact r

def Fits (D : Basis) (a : ℕ) (p : Poly) :=
  ∀ e ∈ p, D.Has a e.1

variable {p q : Poly}

theorem Fits.const (x : ℝ) : D.Fits 1 (Poly.const x) := by
  simp [Fits,Poly.const,one_iff]

theorem Fits.scalar (h : D.Fits a p) (x : ℝ) : D.Fits a (Poly.scalar x p) := by
  intro e he
  obtain ⟨⟨w,c⟩,hp,rfl⟩ := List.mem_map.mp he
  exact h (w,c) hp

theorem Fits.sum (h : D.Fits a p) (g : D.Fits b q) :
    D.Fits (a ||| b) (p ++ q) := by
  intro e he
  exact union_iff.mpr ((List.mem_append.mp he).imp (h e) (g e))

theorem Fits.prod (h : D.Fits a p) (g : D.Fits b q) (e : D.Times a b c) :
    D.Fits c (Poly.prod p q) := by
  intro t ht
  obtain ⟨⟨u,x⟩,hp,hw⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨w,y⟩,hq,rfl⟩ := List.mem_map.mp hw
  exact e (h _ hp) (g _ hq)

theorem Fits.constant (h : D.Fits 1 p) (f g : Key → ℝ) :
    Poly.val f p = Poly.val g p := by
  unfold Poly.val
  congr 1
  apply List.map_congr_left
  rintro ⟨u,x⟩ hx
  have e : u = [] := one_iff.mp (h _ hx)
  rw [e]
  rfl

theorem Fits.square (h : D.Fits a p) (e : D.Times a a c) :
    D.Fits c (Poly.power p 2) :=
  ((Fits.const 1).prod h (.unit a)).prod h e

theorem Fits.cube (h : D.Fits a p) (e : D.Times a a b) (v : D.Times b a c) :
    D.Fits c (Poly.power p 3) := (h.square e).prod h v

end Basis

#print axioms Basis.single_iff
#print axioms Basis.Times.pair
#print axioms Basis.Fits.prod
#print axioms Basis.Fits.constant
end Erdos1020.Slice.Traces.Moments.Code
