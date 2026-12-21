import Erdos1020General.RuleZones

/-! Products of local features and field variables, allowing a power of the selected mark. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

inductive Part where
  | plain (p : List ℕ)
  | field (c : Charge)

def Part.pair : Part → Part → Sample
  | .plain p, .plain q => .raw (p++q)
  | .plain p, .field c | .field c, .plain p => .field c p
  | .field c, .field e => .square c e

def Part.atPair (u : Setup n m r) (s : Tag) (X Y : Row n) : Part → ℝ
  | .plain p => monomial u.c p (s.choose X Y)
  | .field c => c.value m r u.G u.H X

theorem Part.product (u : Setup n m r) (s : Tag) (X Y : Row n) (a b : Part) :
    (a.pair b).expr u s X Y = a.atPair u s X Y * b.atPair u s X Y := by
  cases a <;> cases b <;> simp only [pair,Sample.expr,atPair,mono_append]
  ring

structure LocalTerm where
  mark : ℕ
  part : Part
  coeff : ℝ

def LocalTerm.value (u : Setup n m r) (s : Tag) (t : Zone) (a : LocalTerm) (X Y : Row n) :=
  a.coeff * (chosen u t (s.choose X Y)^a.mark * a.part.atPair u s X Y)

def Book.localCell (v : Book n m r) (a : Traces.State) (t : Zone) (i j : LocalTerm) :=
  i.coeff * j.coeff * v.part (State.tag a) t (i.mark+j.mark) (i.part.pair j.part)

def Book.localBlock (v : Book n m r) (a : Traces.State) (t : Zone) (F : Fin d → LocalTerm) : Sheet :=
  ⟨d,fun i j => v.localCell a t (F i) (F j)⟩

theorem Admissible.localCell (h : Admissible u z) (a : Traces.State) (t : Zone) (i j : LocalTerm) :
    u.book.localCell a t i j = JointAvg r (fun X Y =>
      u.densityOf a t X Y * (i.value u (State.tag a) t X Y * j.value u (State.tag a) t X Y)) := by
  rw [Book.localCell,h.read_state,← JointAvg.scale]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [Part.product,pow_add,LocalTerm.value,LocalTerm.value]
  ring

theorem Admissible.localBlock (h : Admissible u z) (a : Traces.State) (t : Zone)
    (F : Fin d → LocalTerm) : (u.book.localBlock a t F).holds := by
  have hr := h.frame.hr
  simp only [Sheet.holds,Book.localBlock,h.localCell]
  exact a.gram h.line.toPair (by omega) u.M u.T t (fun i => (F i).value u (State.tag a) t)

structure Plain where
  mark : ℕ
  powers : List ℕ
  coeff : ℝ

def Plain.value (u : Setup n m r) (t : Zone) (a : Plain) (X : Row n) :=
  a.coeff * (chosen u t X^a.mark * monomial u.c a.powers X)

def Book.plainCell (v : Book n m r) (a : Traces.State) (t : Zone) (i j : Plain) :=
  i.coeff * j.coeff * v.part (State.tag a) t (i.mark+j.mark) (.raw (i.powers++j.powers))

def Book.fieldCell (v : Book n m r) (a : Traces.State) (t : Zone) (i j : Plain) (c : Charge) :=
  i.coeff * j.coeff * v.part (State.tag a) t (i.mark+j.mark) (.field c (i.powers++j.powers))

def Plain.pair (u : Setup n m r) (a : Traces.State) (t : Zone) (i j : Plain) (X Y : Row n) :=
  i.value u t ((State.tag a).choose X Y) * j.value u t ((State.tag a).choose X Y)

theorem Admissible.plainCell (h : Admissible u z) (a : Traces.State) (t : Zone) (i j : Plain) :
    u.book.plainCell a t i j =
      JointAvg r (fun X Y => u.densityOf a t X Y * i.pair u a t j X Y) := by
  rw [Book.plainCell,h.read_state,← JointAvg.scale]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [Sample.expr,pow_add,Plain.pair,Plain.value,Plain.value,mono_append]
  ring

theorem Admissible.fieldCell (h : Admissible u z) (a : Traces.State) (t : Zone) (i j : Plain)
    (c : Charge) :
    u.book.fieldCell a t i j c = JointAvg r (fun X Y =>
      u.densityOf a t X Y * c.value m r u.G u.H X * i.pair u a t j X Y) := by
  rw [Book.fieldCell,h.read_state,← JointAvg.scale]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [Sample.expr,pow_add,Plain.pair,Plain.value,Plain.value,mono_append]
  ring

#print axioms Part.product
#print axioms Admissible.localBlock
#print axioms Admissible.plainCell
#print axioms Admissible.fieldCell
end Erdos1020.Slice.Traces.Moments
