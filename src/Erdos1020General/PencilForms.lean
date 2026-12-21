import Erdos1020General.PencilTarget

/-! Two-dimensional forms and the shared two-coordinate Schur complement. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

structure Sym where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Sym

def quad (q : Sym) (x y : ℝ) := q.a*x^2 + 2*q.b*x*y + q.c*y^2
def cross (q : Sym) (x y u v : ℝ) := q.a*x*u + q.b*(x*v+y*u) + q.c*y*v
def det (q : Sym) := q.a*q.c - q.b^2
def adj (q : Sym) : Sym := ⟨q.c,-q.b,q.a⟩
def charge (q t : Sym) := q.a*t.a+2*q.b*t.b+q.c*t.c
def Strict (q : Sym) : Prop := 0 < q.a ∧ 0 < q.det
def Nonneg (q : Sym) : Prop := ∀ x y, 0 ≤ q.quad x y
def Pays (q : Sym) : Prop := ∀ t : Sym, t.Nonneg → 0 ≤ q.charge t

variable {q t : Sym}

theorem Strict.nonneg (s : q.Strict) : q.Nonneg := by
  intro x y
  apply nonneg_of_mul_nonneg_left _ s.1
  rw [show q.quad x y * q.a = (q.a*x + q.b*y)^2 + q.det*y^2 by
    unfold quad det; ring]
  exact add_nonneg (sq_nonneg _) (mul_nonneg s.2.le (sq_nonneg _))

theorem Nonneg.last (s : q.Nonneg) : 0 ≤ q.c := by
  simpa [quad] using s 0 1

theorem Nonneg.adj (s : q.Nonneg) : q.adj.Nonneg := by
  intro x y
  convert s y (-x) using 1
  unfold quad Sym.adj
  dsimp
  ring

theorem Strict.pays (s : q.Strict) : q.Pays := by
  intro t h
  apply nonneg_of_mul_nonneg_left _ s.1
  rw [show q.charge t * q.a = t.quad q.a q.b + q.det*t.c by
    unfold charge quad det; ring]
  exact add_nonneg (h _ _) (mul_nonneg s.2.le h.last)

def combine (x : ℝ) (q : Sym) (y : ℝ) (t : Sym) : Sym :=
  ⟨x*q.a+y*t.a, x*q.b+y*t.b, x*q.c+y*t.c⟩

theorem combine_quad (x y u v : ℝ) :
    (combine x q y t).quad u v = x*q.quad u v+y*t.quad u v := by
  simp only [combine,quad]
  ring

end Sym

structure Block where
  p : Sym
  i : ℝ
  j : ℝ
  f : ℝ
  g : ℝ
  h : Sym

namespace Block

def quad (b : Block) (x y l z : ℝ) :=
  b.p.quad x y + 2*((b.i*x+b.j*y)*l + (b.f*x+b.g*y)*z) + b.h.quad l z

def schur (b : Block) : Sym :=
  ⟨b.p.det*b.h.a - b.p.adj.quad b.i b.j,
   b.p.det*b.h.b - b.p.adj.cross b.i b.j b.f b.g,
   b.p.det*b.h.c - b.p.adj.quad b.f b.g⟩

def lastMinor (b : Block) :=
  b.p.det*b.h.det - b.h.c*b.p.adj.quad b.i b.j -
    b.h.a*b.p.adj.quad b.f b.g + 2*b.h.b*b.p.adj.cross b.i b.j b.f b.g +
    (b.i*b.g-b.j*b.f)^2

variable {b : Block}

theorem det_schur : b.schur.det = b.p.det*b.lastMinor := by
  simp only [schur,lastMinor,Sym.det,Sym.quad,Sym.cross,Sym.adj]
  ring

theorem complete (x y l z : ℝ) :
    b.quad x y l z * b.p.det =
      b.p.adj.quad (b.p.a*x+b.p.b*y+b.i*l+b.f*z)
        (b.p.b*x+b.p.c*y+b.j*l+b.g*z) + b.schur.quad l z := by
  simp only [quad,schur,Sym.det,Sym.quad,Sym.adj,Sym.cross]
  ring

theorem test (q : b.p.Strict) (x y l z : ℝ) (h : 0 ≤ b.schur.quad l z) :
    0 ≤ b.quad x y l z := by
  apply nonneg_of_mul_nonneg_left _ q.2
  rw [complete]
  exact add_nonneg (q.nonneg.adj _ _) h

theorem short (q : b.p.Strict) (h : 0 < b.schur.a) (x y l : ℝ) :
    0 ≤ b.quad x y l 0 := by
  apply test q
  simpa [Sym.quad] using mul_nonneg h.le (sq_nonneg l)

theorem long (q : b.p.Strict) (h : 0 < b.schur.a) (d : 0 < b.lastMinor)
    (x y l z : ℝ) : 0 ≤ b.quad x y l z := by
  have t : b.schur.Strict := ⟨h,by rw [det_schur]; exact mul_pos q.2 d⟩
  exact test q _ _ _ _ (t.nonneg _ _)

end Block

#print axioms Sym.Strict.pays
#print axioms Block.det_schur
#print axioms Block.complete
#print axioms Block.short
#print axioms Block.long
end Erdos1020.Slice.Traces.Pencil
