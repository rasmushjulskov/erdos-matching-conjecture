import Erdos1020General.StampWords

/-! Interpretation of the shared program with the integer zero test. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code

noncomputable section

def lit (w : Frame) (n : ℕ) : Result w := some (Sheet.fixed (Ratio.lit w n))

def ops (w : Frame) (args : Scalar → Result w) : Tape.Ops (Result w) where
  input i := some (Sheet.atom w [i])
  arg := args
  zero := lit w 0
  one := lit w 1
  nat := lit w
  add := combine (Sheet.plus w)
  sub x y := combine (Sheet.plus w) x (y.map (Sheet.neg w))
  mul := combine (Sheet.prod w)
  div x y := combine (Sheet.prod w) x (y.bind (Sheet.inverse w))
  neg x := x.map (Sheet.neg w)
  pow x n := x.map fun p => Sheet.power w p n

def Means (s : Point) (w : Frame) (f : Key → ℝ) (u : Result w) (x : ℝ) :=
  ∀ p : Sheet w, u = some p → Sheet.eval s w f p = x

variable {s : Point} {w : Frame} {f : Key → ℝ}
namespace Means
variable {u v : Result w} {x y : ℝ}

theorem some_iff {p : Sheet w} : Means s w f (some p) x ↔ Sheet.eval s w f p = x := by
  simp [Means]

theorem tag_ok (s : Point) (w : Frame) (f : Key → ℝ) (n : ℕ) :
    Means s w f (lit w n) n := by simp [lit,some_iff]

theorem map {a : Sheet w → Sheet w} {b : ℝ → ℝ}
    (hu : Means s w f u x)
    (e : ∀ p, Sheet.eval s w f (a p) = b (Sheet.eval s w f p)) :
    Means s w f (u.map a) (b x) := by
  intro t eq
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp eq
  rw [e,hu p hp]

theorem pair {a : Sheet w → Sheet w → Sheet w} {b : ℝ → ℝ → ℝ}
    (hu : Means s w f u x) (hv : Means s w f v y)
    (e : ∀ p q, Sheet.eval s w f (a p q) = b (Sheet.eval s w f p) (Sheet.eval s w f q)) :
    Means s w f (combine a u v) (b x y) := by
  intro t eq
  obtain ⟨p,hp,w⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp w
  rw [e,hu p hp,hv q hq]

theorem inv (h : Stable Gate.bank s) (hu : Means s w f u x) :
    Means s w f (u.bind (Sheet.inverse w)) x⁻¹ := by
  intro t eq
  obtain ⟨p,hp,w⟩ := Option.bind_eq_some_iff.mp eq
  rw [Sheet.eval_inverse f w s,hu p hp]

theorem sound (h : Stable Gate.bank s) (f : Key → ℝ)
    {args : Scalar → Result w} {t : Scalar → ℝ}
    (ha : ∀ i, Means s w f (args i) (t i)) :
    Tape.Sound (ops w args) (Means s w f) t f where
  input i := by simp [ops,some_iff,evalWord]
  arg := ha
  zero := by simpa [ops] using tag_ok s w f 0
  one := by simpa [ops] using tag_ok s w f 1
  nat := tag_ok s w f
  add a b := pair (b := (·+·)) a b (Sheet.eval_plus f h)
  sub a b := by
    rw [sub_eq_add_neg]
    exact pair (b := (·+·)) a (map (b := Neg.neg) b (Sheet.eval_neg f h))
      (Sheet.eval_plus f h)
  mul a b := pair (b := (·*·)) a b (Sheet.eval_prod f h)
  div a b := by
    rw [div_eq_mul_inv]
    exact pair (b := (·*·)) a (inv h b) (Sheet.eval_prod f h)
  neg a := map (b := Neg.neg) a (Sheet.eval_neg f h)
  pow n a := map (b := (·^n)) a (fun p => Sheet.eval_power f h p n)

end Means

#print axioms Means.pair
#print axioms Means.inv
#print axioms Means.sound
end
end Erdos1020.Stamp
