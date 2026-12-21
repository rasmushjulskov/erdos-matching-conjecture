import Erdos1020General.PencilConnect
import Erdos1020General.WireCaps

/-! Eleven strict inequalities suffice for all of the sharper moment tables. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

section code
open scoped Arithmetic
open Arithmetic
variable {α : Type} [Arithmetic α]

def code (corner : Bool) (q : Data α) :=
  let x := q.x
  let y := q.y
  let b := q.b
  let B := q.B
  let e := b*y/(1-y+b*y)
  let f := (1+x-2*x*y)/(1-x*y)
  let s := 1+x-x*y
  let C := if corner then (7:α)/6 else 4/3
  let pos := fun u v => f*(B-(B-b)*(1-v))/b - f*B*y*(1-(1-b)*(1-u))*s/b
  let neg := fun v => f*(1-B+(B-b-(1-B+B*y)*(1-b)*s)*(1-v))/b
  let en := fun u => ((1-b)*b+square (B-b))*(1-u)/(b*b)
  let star := (1+x-2*x*y)*(1-y)*square (1-B*x*y)/((1+x)*(1-x*y)*square (1-y+b*y))
  [C-pos e (e+1/10), C-neg (e+1/10),
   C-pos (e+1/10) (e+3/10), C-neg (e+3/10),
   4/3-pos (e+3/10) (61/100), 4/3-neg (61/100),
   1-17/20*star,5/4-11/10*star,
   9/5-en e,8/5-en (e+1/10),5/4-en (e+3/10)]

def check (pos : α → Bool) (corner : Bool) (p : Data α) := (code corner p).all pos

end code

section
variable {α : Type} [Arithmetic α] {R : α → ℝ → Prop} {p : Data α} {q : Data ℝ}
variable {c : Bool}

def Valid (q : Inputs) (c : Bool) := ∀ u ∈ @code ℝ reals c (form q), 0 < u

theorem extract_code (s : Sound R) (h : Related R p q) :
    (@code (Link R) (Link.via s) c h.link).map Link.code = code c p := by
  cases c <;> rfl

theorem extract_value (s : Sound R) (h : Related R p q) :
    (@code (Link R) (Link.via s) c h.link).map Link.value = @code ℝ reals c q := by
  cases c <;> rfl

theorem check_sound {q : Inputs} {pos : α → Bool} (s : Sound R)
    (test : ∀ a x, R a x → pos a = true → 0 < x)
    (h : Related R p (form q)) (ok : check pos c p = true) : Valid q c := by
  intro u hu
  rw [← extract_value s h] at hu
  rw [check,← extract_code s h] at ok
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  exact test _ _ t.yes (List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

end

noncomputable section

def fact (q : Inputs) := (1+q.x-2*q.x*q.y)/(1-q.x*q.y)
def scale (q : Inputs) := 1+q.x-q.x*q.y
def upper (q : Inputs) (u v : ℝ) :=
  fact q*(q.B-(q.B-q.b)*(1-v))/q.b -
    fact q*q.B*q.y*(1-(1-q.b)*(1-u))*scale q/q.b
def lower (q : Inputs) (v : ℝ) :=
  fact q*(1-q.B+(q.B-q.b-(1-q.B+q.B*q.y)*(1-q.b)*scale q)*(1-v))/q.b
def maxV (q : Inputs) (u : ℝ) := ((1-q.b)*q.b+(q.B-q.b)^2)*(1-u)/(q.b*q.b)
def radius (d : Bool) : ℝ := if d then 7/6 else 4/3

theorem values (q : Inputs) (d : Bool) :
    @code ℝ reals d (form q) =
      let c := radius d
      let e := left q
      [c-upper q e (e+1/10), c-lower q (e+1/10),
       c-upper q (e+1/10) (e+3/10), c-lower q (e+3/10),
       4/3-upper q (e+3/10) (61/100),4/3-lower q (61/100),
       1-17/20*star q,5/4-11/10*star q,
       9/5-maxV q e,8/5-maxV q (e+1/10),5/4-maxV q (e+3/10)] := by
  cases d <;> rfl

end

#print axioms extract_code
#print axioms extract_value
#print axioms check_sound
#print axioms values
end Erdos1020.Slice.Traces.Pencil.Calc.Caps
