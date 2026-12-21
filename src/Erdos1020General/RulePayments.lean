import Erdos1020General.RuleProducts

/-! Positive matrices weighted by the two upper residuals and the lower conditional residual. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

def Book.paidBlock (v : Book n m r) (a : Traces.State) (t : Zone) (F : Fin d → Plain) : Sheet :=
  ⟨d,fun i j => v.fieldCell a t (F i) (F j) .U⟩

def Book.smallCell (v : Book n m r) (a : Traces.State) (t : Zone) (i j : Plain) :=
  (1-lowerFail m r-v.h)*v.plainCell a t i j + rate n r*v.fieldCell a t i j .J

def Book.smallBlock (v : Book n m r) (a : Traces.State) (t : Zone) (F : Fin d → Plain) : Sheet :=
  ⟨d,fun i j => v.smallCell a t (F i) (F j)⟩

def Book.bottomCell (v : Book n m r) (t : Zone) (i j : Plain) :=
  v.fieldCell .h t i j .U - 1/lowWeight (m+1) r *
    ((1-xParam m*(1/(r:ℝ)))*(upWeight m r-v.h)*v.plainCell .h t i j +
      xParam m*v.fieldCell .h t i j .J)

def Book.bottomBlock (v : Book n m r) (t : Zone) (F : Fin d → Plain) : Sheet :=
  ⟨d,fun i j => v.bottomCell t (F i) (F j)⟩

def Book.capTest (v : Book n m r) (a : Traces.State) :=
  upWeight m r * v.field (State.tag a) .U [] -
    rate n r * lowWeight (m+1) r * v.square (State.tag a) .U .U

theorem Admissible.smallCell (h : Admissible u z) (a : Traces.State) (t : Zone) (i j : Plain) :
    u.book.smallCell a t i j = JointAvg r (fun X Y =>
      u.densityOf a t X Y * topPrice m r u.H X * i.pair u a t j X Y) := by
  rw [Book.smallCell,h.read_h,h.plainCell,h.fieldCell,← JointAvg.scale,← JointAvg.scale,
    ← JointAvg.add]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [topPrice,Charge.value]
  ring

theorem Admissible.bottomCell (h : Admissible u z) (t : Zone) (i j : Plain) :
    u.book.bottomCell t i j = JointAvg r (fun X Y =>
      zoneWeight (r-1) u.M u.T t Y * u.H Y * lowerPrice m r u.G u.H X *
        (i.value u t Y * j.value u t Y)) := by
  rw [Book.bottomCell,h.read_h,h.plainCell,h.fieldCell,h.fieldCell,← JointAvg.scale,
    ← JointAvg.scale,← JointAvg.add,← JointAvg.scale,← JointAvg.sub]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [Charge.value,Setup.densityOf,State.select,State.mass,Plain.pair,
    State.tag,Tag.choose,Tag.lower,↓reduceIte,lowerPrice]
  ring

theorem Admissible.upperBlocks (h : Admissible u z) (a : Traces.State) (ha : a.good)
    (t : Zone) (F : Fin d → Plain) :
    (u.book.paidBlock a t F).holds ∧ (u.book.smallBlock a t F).holds := by
  obtain ⟨p,q,-⟩ := h.frame.upper_grams h.line.toPair h.previous.rows a ha t
    (fun i X Y => (F i).value u t ((State.tag a).choose X Y))
  simp only [Sheet.holds,Book.paidBlock,Book.smallBlock,h.fieldCell,h.smallCell]
  exact ⟨p,q⟩

theorem Admissible.bottomBlock (h : Admissible u z) (t : Zone) (F : Fin d → Plain) :
    (u.book.bottomBlock t F).holds := by
  simp only [Sheet.holds,Book.bottomBlock,h.bottomCell]
  exact h.frame.lower_gram h.line.toPair h.previous.rows t (fun i => (F i).value u t)

theorem Admissible.capTest (h : Admissible u z) (a : Traces.State) (ha : a.good) :
    0 ≤ u.book.capTest a := by
  have p := (h.frame.upper_grams h.line.toPair h.previous.rows a ha .whole
    (fun (_ : Fin 1) _ _ => 1)).2.2 (fun _ => 1)
  have e : u.book.capTest a = JointAvg r (fun X Y => a.select r u.M u.T .whole X Y *
      a.mass u.G u.H X Y * Traces.topCap m r u.G u.H X) := by
    rw [Book.capTest,read_field,read_square,← JointAvg.scale,← JointAvg.scale,← JointAvg.sub]
    refine JointAvg.congr fun X _ Y _ => ?_
    have s : a.select r u.M u.T .whole X Y = 1 := by cases a <;> rfl
    simp only [state_tag,monomial,List.map_nil,List.prod_nil,s,Charge.value,Traces.topCap]
    ring
  rw [e]
  simpa [form,localGram] using p

#print axioms Admissible.upperBlocks
#print axioms Admissible.bottomBlock
#print axioms Admissible.capTest
end Erdos1020.Slice.Traces.Moments
