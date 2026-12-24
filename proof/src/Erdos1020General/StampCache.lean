import Erdos1020General.StampRows

/-! A checkpoint specifies just the parts used by reduction. The hidden
real function and its proof are preserved, so inserting a checked value
does not change even the proof-carrying calculation. -/

namespace Erdos1020.Stamp.Cache
open Symbolic

abbrev Number := ℤ × ℕ × Power × List ℕ
abbrev Image := List (Word × Number)

noncomputable section
variable {w : Frame}

def parts (q : Ratio w) : Number :=
  (q.num.data.z,q.num.data.weight,q.num.data.cap,q.ds)
def flat (l : Sheet w) : Image := l.map fun (k,q) => (k,parts q)
def report (t : Result w) := t.map flat

def put (v : Number) (q : Ratio w) (h : parts q = v) : Ratio w :=
  ⟨⟨⟨v.1,v.2.1,v.2.2.1⟩, q.num.value, fun s => by rw [← h]; exact q.num.law s⟩,v.2.2.2⟩

theorem put_ok (v : Number) (q : Ratio w) (h : parts q = v) : put v q h = q := by
  subst v
  rfl

def first (p : Sheet w) := (p.headD ([],Ratio.lit w 0)).2

theorem head_eq {p : Sheet w} {a : Word × Number} {v : Image}
    (h : flat p = a::v) : parts (first p) = a.2 := by
  cases p with
  | nil => contradiction
  | cons q p =>
    rw [flat,List.map_cons,List.cons.injEq] at h
    exact congrArg Prod.snd h.1

theorem tail_eq {p : Sheet w} {a : Word × Number} {v : Image}
    (h : flat p = a::v) : flat p.tail = v := by
  cases p with
  | nil => contradiction
  | cons q p =>
    rw [flat,List.map_cons,List.cons.injEq] at h
    exact h.2

def fill : (v : Image) → (p : Sheet w) → flat p = v → Sheet w
  | [],_,_ => []
  | a::v,p,h => (a.1,put a.2 (first p) (head_eq h)) :: fill v p.tail (tail_eq h)

theorem fill_ok (v : Image) (p : Sheet w) (h : flat p = v) : fill v p h = p := by
  induction v generalizing p with
  | nil =>
    cases p with
    | nil => rfl
    | cons => contradiction
  | cons a v ih =>
    cases p with
    | nil => contradiction
    | cons x p =>
      have e : x.1 = a.1 := by
        have g := h
        rw [flat,List.map_cons,List.cons.injEq] at g
        exact congrArg Prod.fst g.1
      rw [fill,put_ok,ih,← e]
      rfl

theorem read_ok {p : Result w} {v : Image} (h : report p = some v) :
    flat (p.getD []) = v := by
  cases p with
  | none => contradiction
  | some l => exact Option.some.inj h

def saved (v : Image) (p : Result w) (h : report p = some v) : Result w :=
  some (fill v (p.getD []) (read_ok h))

theorem saved_ok (v : Image) (p : Result w) (h : report p = some v) : saved v p h = p := by
  rw [saved,fill_ok]
  cases p with
  | none => contradiction
  | some => rfl

end

#print axioms put_ok
#print axioms fill_ok
#print axioms saved_ok
end Erdos1020.Stamp.Cache
