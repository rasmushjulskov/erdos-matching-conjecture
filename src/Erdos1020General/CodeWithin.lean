import Erdos1020General.CodeMask

/-! Rules for certifying the columns and divisions of each arithmetic expression. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

/-- The two uses are the primitive coordinates and the original lookups. -/
structure Meaning (K : Type) where
  read : (Scalar → ℝ) → (Key → ℝ) → K → ℝ
  code : (Scalar → ℝ) → K → Poly

def prim : Meaning Key := ⟨fun _ f => f, fun _ => letter⟩

def outer : Meaning Entry := ⟨fun s f e => value s f e.expr, replace⟩

variable {K : Type} {D : Basis} {V : Meaning K} {a b : Term K}

structure Within (D : Basis) (V : Meaning K) (a : Term K) (i : ℕ) : Prop where
  ok : ∀ s f, Poly.val f (expand s (V.code s) a) = value s (V.read s f) a
  span : ∀ s, D.Fits i (expand s (V.code s) a)

namespace Within

theorem primitive (x : Key) (h : D.col i = [x]) :
    Within D prim (.atom x) (2^i) := by
  constructor
  · intro s f
    simp [expand,value,prim,letter,Poly.val,word]
  · intro s e he
    simp only [prim,expand,letter,List.mem_singleton] at he
    rw [he,Basis.single_iff,h]

theorem lookup (e : Entry) (h : Within D prim e.expr i) :
    Within D outer (.atom e) i := ⟨h.ok,h.span⟩

theorem arg (u : Scalar) : Within D V (.arg u) 1 :=
  ⟨fun _ _ => Poly.val_const _ _, fun _ => .const _⟩

theorem zero : Within D V .zero 1 :=
  ⟨fun _ _ => Poly.val_const _ _, fun _ => .const _⟩

theorem one : Within D V .one 1 :=
  ⟨fun _ _ => Poly.val_const _ _, fun _ => .const _⟩

theorem nat (d : ℕ) : Within D V (.nat d) 1 :=
  ⟨fun _ _ => Poly.val_const _ _, fun _ => .const _⟩

theorem add (h : Within D V a i) (g : Within D V b j) :
    Within D V (.add a b) (i ||| j) := by
  refine ⟨?_,fun s => (h.span s).sum (g.span s)⟩
  intro s f
  rw [expand,value,Poly.val_append,h.ok,g.ok]

theorem sub (h : Within D V a i) (g : Within D V b j) :
    Within D V (.sub a b) (i ||| j) := by
  refine ⟨?_,fun s => (h.span s).sum ((g.span s).scalar _)⟩
  intro s f
  rw [expand,value,Poly.val_append,Poly.val_scalar,h.ok,g.ok,neg_one_mul,sub_eq_add_neg]

theorem neg (h : Within D V a i) : Within D V (.neg a) i := by
  refine ⟨?_,fun s => (h.span s).scalar _⟩
  intro s f
  rw [expand,value,Poly.val_scalar,h.ok,neg_one_mul]

theorem mul (h : Within D V a i) (g : Within D V b j) (t : D.Times i j k) :
    Within D V (.mul a b) k := by
  refine ⟨?_,fun s => (h.span s).prod (g.span s) t⟩
  intro s f
  rw [expand,value,Poly.val_prod,h.ok,g.ok]

theorem lmul (h : Within D V a 1) (g : Within D V b j) :
    Within D V (.mul a b) j := h.mul g (.unit j)

theorem rmul (h : Within D V a i) (g : Within D V b 1) :
    Within D V (.mul a b) i := h.mul g (Basis.Times.unit i).flip

theorem div (h : Within D V a i) (g : Within D V b 1) : Within D V (.div a b) i := by
  refine ⟨?_,fun s => (h.span s).scalar _⟩
  intro s f
  rw [expand,value,Poly.val_scalar,(g.span s).constant _ f,h.ok,g.ok,div_eq_mul_inv,mul_comm]

theorem square (h : Within D V a i) (t : D.Times i i k) :
    Within D V (.pow a 2) k := by
  refine ⟨?_,fun s => (h.span s).square t⟩
  intro s f
  rw [expand,value,Poly.val_power,h.ok]

theorem cube (h : Within D V a i) (t : D.Times i i j) (v : D.Times j i k) :
    Within D V (.pow a 3) k := by
  refine ⟨?_,fun s => (h.span s).cube t v⟩
  intro s f
  rw [expand,value,Poly.val_power,h.ok]

theorem pow (h : Within D V a 1) (d : ℕ) : Within D V (.pow a d) 1 := by
  constructor
  · intro s f
    rw [expand,value,Poly.val_power,h.ok]
  intro s
  rw [expand]
  induction d with
  | zero => exact .const 1
  | succ d ih => exact ih.prod (h.span s) (.unit 1)

theorem widen (h : Within D V a i) (e : i &&& j = i) : Within D V a j := by
  refine ⟨h.ok,?_⟩
  exact fun s x hx => (h.span s x hx).weaken e

end Within

#print axioms Within.primitive
#print axioms Within.lookup
#print axioms Within.mul
#print axioms Within.div
#print axioms Within.pow
#print axioms Within.widen
end Erdos1020.Slice.Traces.Moments.Code
