import Erdos1020General.PencilOps

/-! Arithmetic for a parameter on a closed interval and a bounded last coefficient. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Arithmetic

/-- An iterated decomposition into a constant term and a multiple of t.
The last coefficient bounds the entire remainder. -/
def Jet (α : Type) : ℕ → Type
  | 0 => α
  | n+1 => α × Jet α n

namespace Jet

variable {α : Type} [A : Arithmetic α]

def const (a : α) : (n : ℕ) → Jet α n
  | 0 => a
  | n+1 => (a,const (A.number 0) n)

def map (f : α → α) : (n : ℕ) → Jet α n → Jet α n
  | 0,a => f a
  | n+1,(a,v) => (f a,map f n v)

def zip (f : α → α → α) : (n : ℕ) → Jet α n → Jet α n → Jet α n
  | 0,a,b => f a b
  | n+1,(a,v),(b,w) => (f a b,zip f n v w)

def eval (u : α) : (n : ℕ) → Jet α n → α
  | 0,a => a
  | n+1,(a,v) => A.plus a (A.times u (eval u n v))

def cut (u : α) : (n : ℕ) → Jet α (n+1) → Jet α n
  | 0,(a,v) => A.plus a (A.times u v)
  | n+1,(a,v) => (a,cut u n v)

def prod (u : α) : (n : ℕ) → Jet α n → Jet α n → Jet α n
  | 0,a,b => A.times a b
  | n+1,(a,v),(b,w) =>
    (A.times a b, zip A.plus n (map (A.times a) n w) (prod u n v (cut u n (b,w))))

def quot (u : α) : (n : ℕ) → Jet α n → Jet α n → Jet α n
  | 0,a,b => A.ratio a b
  | n+1,(a,v),(b,w) =>
    let c := A.ratio a b
    (c,quot u n (zip A.minus n v (map (A.times c) n w)) (cut u n (b,w)))

@[instance_reducible] def ops (u : α) (n : ℕ) : Arithmetic (Jet α n) where
  number i := const (A.number i) n
  plus := zip A.plus n
  minus := zip A.minus n
  times := prod u n
  ratio := quot u n
  opposite := map A.opposite n
  square a := prod u n a a

def captures (R : α → ℝ → Prop) (t : ℝ) : (n : ℕ) → Jet α n → ℝ → Prop
  | 0,a,x => R a x
  | n+1,(a,v),x => ∃ c d, R a c ∧ captures R t n v d ∧ x = c+t*d

omit [Arithmetic α] in
theorem cons {R : α → ℝ → Prop} {t : ℝ} {n : ℕ} {a : α} {v : Jet α n} {x y : ℝ}
    (h : R a x) (g : captures R t n v y) : captures R t (n+1) (a,v) (x+t*y) :=
  by rw [captures]; exact ⟨x,y,h,g,rfl⟩

end Jet
#print axioms Jet.cons
end Erdos1020.Slice.Traces.Pencil.Calc
