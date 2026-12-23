import Init

/- A small diamond of proof dependencies. A type, a definition and a theorem
   use universes. The last theorem uses an earlier proof through a definition. -/
namespace SplitExample

universe u

inductive Flag where
  | on
  | off

def pass {α : Sort u} (a : α) : α := a

theorem first {α : Sort u} (a : α) : pass a = a := Eq.refl a

theorem left (a : Flag) : pass a = a := first a

theorem right : pass Flag.off = Flag.off := first Flag.off

def saved : pass Flag.off = Flag.off := right

theorem join : pass Flag.on = Flag.on ∧ pass Flag.off = Flag.off :=
  And.intro (left Flag.on) saved

end SplitExample
