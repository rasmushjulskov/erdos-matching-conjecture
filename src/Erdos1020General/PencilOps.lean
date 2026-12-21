import Erdos1020General.PencilPrice

/-! A single arithmetic program for exact fractions and bounds on an entire strip. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

class Arithmetic (α : Type) where
  number : ℕ → α
  plus : α → α → α
  minus : α → α → α
  times : α → α → α
  ratio : α → α → α
  opposite : α → α
  square : α → α

namespace Arithmetic
variable {α : Type} [Arithmetic α]

scoped instance (n : ℕ) : OfNat α n := ⟨number n⟩
scoped instance : Add α := ⟨plus⟩
scoped instance : Sub α := ⟨minus⟩
scoped instance : Mul α := ⟨times⟩
scoped instance : Div α := ⟨ratio⟩
scoped instance : Neg α := ⟨opposite⟩

end Arithmetic

structure Data (α : Type) where
  x : α
  y : α
  b : α
  B : α
  change : α

def Data.map {α β : Type} (f : α → β) (q : Data α) : Data β :=
  ⟨f q.x,f q.y,f q.b,f q.B,f q.change⟩

noncomputable def realNumber : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => ((n+2:ℕ) : ℝ)

@[instance_reducible] noncomputable def reals : Arithmetic ℝ where
  number := realNumber
  plus := (· + ·)
  minus := (· - ·)
  times := (· * ·)
  ratio := (· / ·)
  opposite := (- ·)
  square := (· ^ 2)

theorem realNumber_eq (n : ℕ) : realNumber n = (n:ℝ) := by
  match n with
  | 0 | 1 => simp [realNumber]
  | _+2 => rfl

structure Sound {α : Type} [A : Arithmetic α] (R : α → ℝ → Prop) : Prop where
  number : ∀ i, R (A.number i) (realNumber i)
  plus : ∀ {a b x y}, R a x → R b y → R (A.plus a b) (x+y)
  minus : ∀ {a b x y}, R a x → R b y → R (A.minus a b) (x-y)
  times : ∀ {a b x y}, R a x → R b y → R (A.times a b) (x*y)
  ratio : ∀ {a b x y}, R a x → R b y → R (A.ratio a b) (x/y)
  opposite : ∀ {a x}, R a x → R (A.opposite a) (-x)
  square : ∀ {a x}, R a x → R (A.square a) (x^2)

structure Link {α : Type} (R : α → ℝ → Prop) where
  code : α
  value : ℝ
  yes : R code value

namespace Link
variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop}

@[instance_reducible] noncomputable def via (s : Sound R) : Arithmetic (Link R) where
  number i := ⟨_,_,s.number i⟩
  plus a b := ⟨_,_,s.plus a.yes b.yes⟩
  minus a b := ⟨_,_,s.minus a.yes b.yes⟩
  times a b := ⟨_,_,s.times a.yes b.yes⟩
  ratio a b := ⟨_,_,s.ratio a.yes b.yes⟩
  opposite a := ⟨_,_,s.opposite a.yes⟩
  square a := ⟨_,_,s.square a.yes⟩

end Link

structure Related {α : Type} (R : α → ℝ → Prop) (q : Data α) (s : Data ℝ) : Prop where
  x : R q.x s.x
  y : R q.y s.y
  b : R q.b s.b
  B : R q.B s.B
  change : R q.change s.change

def Related.link {α : Type} {R : α → ℝ → Prop} {q : Data α} {s : Data ℝ}
    (h : Related R q s) : Data (Link R) :=
  ⟨⟨_,_,h.x⟩,⟨_,_,h.y⟩,⟨_,_,h.b⟩,⟨_,_,h.B⟩,⟨_,_,h.change⟩⟩

#print axioms realNumber_eq
end Erdos1020.Slice.Traces.Pencil.Calc
