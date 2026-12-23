import Erdos1020General.StampFrame

/-! A small representation with a zero test valid for arbitrary real inputs.
The unsigned weight bounds the sum of absolute coefficients before cancellation. -/

namespace Erdos1020.Stamp
open Symbolic

structure Value where
  z : ℤ
  weight : ℕ
  cap : Power
  deriving Repr

namespace Value
def zero : Value := ⟨0,0,{}⟩
def atom (w : Frame) (u : Power) (v : ℤ) : Value :=
  ⟨v <<< (shift*w.slot u),v.natAbs,u⟩
def plus (a b : Value) : Value := ⟨a.z+b.z,a.weight+b.weight,hull a.cap b.cap⟩
def times (a b : Value) : Value := ⟨a.z*b.z,a.weight*b.weight,a.cap.join b.cap⟩
def neg (a : Value) : Value := ⟨-a.z,a.weight,a.cap⟩
def clear (w : Frame) (a : Value) : Bool :=
  a.z == 0 && decide (a.weight < radix) && w.safe a.cap
end Value

def raw (w : Frame) (l : P) : Dyad.Digits :=
  l.map fun u => (w.slot u.1,u.2)

def mass (l : P) := Dyad.size (raw ⟨1,1,1,1⟩ l)
def record (w : Frame) (l : P) := encode (raw w l)

def Rep (w : Frame) (s : Point) (a : Value) (x : ℝ) : Prop :=
  ∃ l : P, record w l = a.z ∧ mass l ≤ a.weight ∧
    (∀ p ∈ l, Under p.1 a.cap) ∧ P.eval s l = x

variable {l : P} {w : Frame} {s : Point} {a b : Value} {x y : ℝ}

@[simp] theorem mass_cons (i : Power) (v : ℤ) (l : P) :
    mass ((i,v)::l) = v.natAbs + mass l := rfl
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem record_nil (w : Frame) : record w [] = 0 := rfl
theorem record_cons (w : Frame) (i : Power) (v : ℤ) (l : P) :
    record w ((i,v)::l) = v*(radix:ℤ)^(w.slot i) + record w l :=
  encode_cons _ _ _
theorem eval_cons (s : Point) (i : Power) (v : ℤ) (l : P) :
    P.eval s ((i,v)::l) = Power.atPoint s i * v + P.eval s l :=
  val_cons _ _ _ _ _

theorem size_raw (w : Frame) (l : P) : Dyad.size (raw w l) = mass l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i,v⟩
    exact congrArg (v.natAbs + ·) ih

theorem read_raw (f : ℕ → ℝ)
    (h : ∀ p ∈ l, f (w.slot p.1) = Power.atPoint s p.1) :
    Dyad.eval f (raw w l) = P.eval s l := by
  induction l with
  | nil => simp [raw,Dyad.eval]
  | cons p l ih =>
    rcases p with ⟨i,v⟩
    have e : f (w.slot i) = Power.atPoint s i := h _ List.mem_cons_self
    have k := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change (v:ℝ) * f (w.slot i) + Dyad.eval f (raw w l) = _
    rw [k,e,eval_cons,mul_comm]

/-- A message smaller than one radix step cannot cancel a nonzero digit. -/
theorem Rep.clear (h : Rep w s a x) (q : a.clear w = true) : x = 0 := by
  obtain ⟨l,c,b,v,rfl⟩ := h
  simp only [Value.clear,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at q
  have bound : Dyad.size (raw w l) < radix := by
    rw [size_raw]
    exact lt_of_le_of_lt b q.1.2
  classical
  let f := fun i : ℕ =>
    if h : ∃ t, Under t a.cap ∧ w.slot t = i then Power.atPoint s h.choose else 0
  have hf : ∀ p ∈ l, f (w.slot p.1) = Power.atPoint s p.1 := by
    intro p hp
    have k : ∃ t, Under t a.cap ∧ w.slot t = w.slot p.1 := ⟨p.1,v _ hp,rfl⟩
    dsimp [f]
    rw [dif_pos k,w.slot_inj q.2 k.choose_spec.1 (v _ hp) k.choose_spec.2]
  rw [← read_raw f hf]
  exact zero_digits (c.trans q.1.1) bound f

theorem Rep.zero (w : Frame) (s : Point) : Rep w s Value.zero 0 :=
  ⟨[],rfl,le_refl _,by simp,P.eval_nil s⟩

theorem Rep.atom (w : Frame) (s : Point) (i : Power) (v : ℤ) :
    Rep w s (Value.atom w i v) (Power.atPoint s i * (v:ℝ)) := by
  refine ⟨[(i,v)],?_,le_refl _,?_,P.eval_atom _ _ _⟩
  · simp [record,raw,encode,Value.atom]
  simp [Value.atom,under_self]

#print axioms Rep.clear
#print axioms Rep.atom
end Erdos1020.Stamp
