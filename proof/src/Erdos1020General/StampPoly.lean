import Erdos1020General.StampProduct

/-! The value is evaluated with integer arithmetic. The function field
is used only to state the invariant, and is never compared. -/

namespace Erdos1020.Stamp
open Symbolic

noncomputable section

structure Poly (w : Frame) where
  data : Value
  value : Point → ℝ
  law : ∀ s, Rep w s data (value s)

namespace Poly
variable {w : Frame}

def atom (w : Frame) (i : Power) (v : ℤ) : Poly w :=
  ⟨Value.atom w i v,fun s => Power.atPoint s i * v,fun s => Rep.atom w s i v⟩

def zero (w : Frame) : Poly w := ⟨Value.zero,fun _ => 0,Rep.zero w⟩

def lit (w : Frame) (n : ℕ) : Poly w :=
  ⟨⟨n,n,{}⟩,fun _ => n,by
    intro s
    have e := Rep.atom w s {} n
    simpa [Power.atPoint,Value.atom,Frame.slot] using e⟩

def add (a b : Poly w) : Poly w :=
  ⟨a.data.plus b.data,fun s => a.value s + b.value s,
    fun s => (a.law s).plus (b.law s)⟩

def mul (a b : Poly w) : Poly w :=
  ⟨a.data.times b.data,fun s => a.value s * b.value s,
    fun s => (a.law s).times (b.law s)⟩

def neg (a : Poly w) : Poly w :=
  ⟨a.data.neg,fun s => -a.value s,fun s => (a.law s).neg⟩

def agrees (a b : Poly w) := (a.data.plus b.data.neg).clear w
def vanishes (a : Poly w) := a.data.clear w

theorem agrees_ok {a b : Poly w} (h : a.agrees b = true) (s : Point) :
    a.value s = b.value s := (a.law s).same (b.law s) h

theorem vanishes_ok {a : Poly w} (h : a.vanishes = true) (s : Point) :
    a.value s = 0 := (a.law s).clear h

def load (w : Frame) : P → Poly w
  | [] => zero w
  | (u,v)::l => (atom w u v).add (load w l)

theorem load_eq (w : Frame) (s : Point) (p : P) :
    (load w p).value s = P.eval s p := by
  induction p with
  | nil => simp [load,zero]
  | cons i l ih =>
    rcases i with ⟨u,v⟩
    rw [load,eval_cons,← ih]
    rfl

def gate (w : Frame) (i : ℕ) := load w (entry Gate.bank i)

def factors (p : Poly w) : List ℕ → Poly w
  | [] => p
  | i::l => factors (p.mul (gate w i)) l

theorem factors_eq (s : Point) (p : Poly w) (l : List ℕ) :
    (p.factors l).value s = p.value s * den s Gate.bank l := by
  induction l generalizing p with
  | nil => simp [factors]
  | cons i l ih =>
    rw [factors,ih,den_cons,← mul_assoc]
    simp only [mul,gate,load_eq]

end Poly

end

#print axioms Poly.agrees_ok
#print axioms Poly.factors_eq
end Erdos1020.Stamp
