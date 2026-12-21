import Erdos1020General.SymbolWords

/-! Lift all arithmetic on moments to operations that can reject a proposed division. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

def ops (D : Bank) (args : Scalar → Input) : Tape.Ops Input where
  input i := some (Form.atom [i])
  arg := args
  zero := tag 0
  one := tag 1
  nat := tag
  add := combine (Form.plus D)
  sub x y := combine (Form.plus D) x (y.map (Form.neg D))
  mul := combine (Form.prod D)
  div x y := combine (Form.prod D) x (y.bind (Form.inverse D))
  neg x := x.map (Form.neg D)
  pow x n := x.map fun p => Form.power D p n

def Holds (s : Point) (D : Bank) (f : Key → ℝ) (u : Input) (x : ℝ) :=
  ∀ p : Form, u = some p → Form.eval s D f p = x

variable {s : Point} {D : Bank} {f : Key → ℝ}
namespace Holds
variable {u v : Input} {x y : ℝ}

theorem some_iff {p : Form} : Holds s D f (some p) x ↔ Form.eval s D f p = x := by
  simp [Holds]

theorem tag_ok (s : Point) (D : Bank) (f : Key → ℝ) (n : ℕ) :
    Holds s D f (tag n) n := by simp [tag,some_iff]

theorem map {a : Form → Form} {b : ℝ → ℝ}
    (hu : Holds s D f u x)
    (e : ∀ p, Form.eval s D f (a p) = b (Form.eval s D f p)) :
    Holds s D f (u.map a) (b x) := by
  intro t eq
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp eq
  rw [e,hu p hp]

theorem pair {a : Form → Form → Form} {b : ℝ → ℝ → ℝ}
    (hu : Holds s D f u x) (hv : Holds s D f v y)
    (e : ∀ p q, Form.eval s D f (a p q) = b (Form.eval s D f p) (Form.eval s D f q)) :
    Holds s D f (combine a u v) (b x y) := by
  intro t eq
  obtain ⟨p,hp,w⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp w
  rw [e,hu p hp,hv q hq]

theorem inv (h : Stable D s) (hu : Holds s D f u x) :
    Holds s D f (u.bind (Form.inverse D)) x⁻¹ := by
  intro t eq
  obtain ⟨p,hp,w⟩ := Option.bind_eq_some_iff.mp eq
  rw [Form.eval_inverse f h w,hu p hp]

theorem sound (h : Stable D s) (f : Key → ℝ)
    {args : Scalar → Input} {t : Scalar → ℝ}
    (ha : ∀ i, Holds s D f (args i) (t i)) :
    Tape.Sound (ops D args) (Holds s D f) t f where
  input i := by simp [ops,some_iff,evalWord]
  arg := ha
  zero := by simpa [ops] using tag_ok s D f 0
  one := by simpa [ops] using tag_ok s D f 1
  nat := tag_ok s D f
  add a b := pair (b := (·+·)) a b (Form.eval_plus f h)
  sub a b := by
    rw [sub_eq_add_neg]
    exact pair (b := (·+·)) a (map (b := Neg.neg) b (Form.eval_neg f h))
      (Form.eval_plus f h)
  mul a b := pair (b := (·*·)) a b (Form.eval_prod f h)
  div a b := by
    rw [div_eq_mul_inv]
    exact pair (b := (·*·)) a (inv h b) (Form.eval_prod f h)
  neg a := map (b := Neg.neg) a (Form.eval_neg f h)
  pow n a := map (b := (·^n)) a (fun p => Form.eval_power f h p n)

end Holds

#print axioms Holds.pair
#print axioms Holds.inv
#print axioms Holds.sound
end Erdos1020.Symbolic
