import Erdos1020General.StampFraction

/-! Only the moment words still need sorting. Coefficient equality and
vanishing are tested by integer arithmetic. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code

noncomputable section

abbrev Sheet (w : Frame) := Terms Word (Ratio w)
abbrev Result (w : Frame) := Option (Sheet w)

namespace Sheet

def rules (w : Frame) : Rules Word (Ratio w) where
  le x y := decide (x ≤ y)
  add := Ratio.add
  zero := Ratio.vanishes
  join x y := sorted (x++y)
  times := Ratio.mul
  opposite := Ratio.neg

def fixed {w : Frame} (x : Ratio w) : Sheet w := if x.vanishes then [] else [([],x)]
def atom (w : Frame) (v : Word) : Sheet w := [(v,Ratio.lit w 1)]
def plus (w : Frame) (p q : Sheet w) := (rules w).sum p q
def prod (w : Frame) (p q : Sheet w) := (rules w).product p q
def neg (w : Frame) (l : Sheet w) := (rules w).minus l
def power (w : Frame) (l : Sheet w) : ℕ → Sheet w
  | 0 => fixed (Ratio.lit w 1)
  | j+1 => prod w (power w l j) l

def inverse (w : Frame) : Sheet w → Result w
  | [([],c)] => c.inverse.map fixed
  | _ => none

def eval (s : Point) (w : Frame) (f : Key → ℝ) :=
  val (evalWord f) (Ratio.eval (w := w) s)

variable {s : Point} {w : Frame} (f : Key → ℝ)

theorem correct (h : Stable Gate.bank s) :
    (rules w).Correct (evalWord f) (Ratio.eval s) where
  add := Ratio.eval_add h
  zero _ e := Ratio.eval_zero e s
  join i j := by
    change evalWord f (sorted (i++j)) = _
    rw [eval_sorted]
    simp [evalWord]
  times := Ratio.eval_mul s
  opposite := Ratio.eval_neg s

@[simp] theorem eval_fixed (s : Point) (w : Frame) (x : Ratio w) :
    eval s w f (fixed x) = Ratio.eval s x := by
  unfold fixed
  split
  · rename_i e; rw [Ratio.eval_zero e]; exact val_nil _ _
  rw [eval,val_cons,val_nil]
  simp [evalWord]

@[simp] theorem eval_atom (s : Point) (w : Frame) (u : Word) :
    eval s w f (atom w u) = evalWord f u := by simp [atom,eval]

theorem eval_plus (h : Stable Gate.bank s) (l t : Sheet w) :
    eval s w f (plus w l t) = eval s w f l + eval s w f t :=
  (correct f h).toCorrect.sum _ l t

theorem eval_neg (h : Stable Gate.bank s) (l : Sheet w) :
    eval s w f (neg w l) = -eval s w f l := (correct f h).minus l

theorem eval_prod (h : Stable Gate.bank s) (l t : Sheet w) :
    eval s w f (prod w l t) = eval s w f l * eval s w f t :=
  (correct f h).product l t

theorem eval_power (h : Stable Gate.bank s) (l : Sheet w) (n : ℕ) :
    eval s w f (power w l n) = (eval s w f l)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,eval_prod f h,ih,pow_succ]

theorem eval_inverse {l t : Sheet w} (ok : inverse w l = some t) (s : Point) :
    eval s w f t = (eval s w f l)⁻¹ := by
  unfold inverse at ok
  split at ok
  · obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [eval_fixed,Ratio.eval_inverse e s]
    simp [eval,evalWord]
  contradiction

end Sheet
end

#print axioms Sheet.correct
#print axioms Sheet.eval_power
#print axioms Sheet.eval_inverse
end Erdos1020.Stamp
