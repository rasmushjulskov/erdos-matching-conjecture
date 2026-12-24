import Erdos1020General.FastAgree
import Erdos1020General.SignWitnessK5R3Low

/-! Connect the integer table to the column-major sign checker. -/

namespace Erdos1020.Pocket.Fast

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

open Erdos1020.Slice.SignWitness

def signed (t : SignWitness.Entry) : ℕ × ℤ := (t.row,(t.num.p : ℤ)-t.num.n)

def copy (a : SignWitness.Table) : Source := a.map (List.map signed)

theorem copy_entry (D i : ℕ) (c : SignWitness.Col) :
    entry D i (c.map signed) = (numAt i c).val / D := by
  induction c with
  | nil => simp [entry,numAt]
  | cons t c ih =>
    rw [List.map_cons,entry,List.map_cons,List.sum_cons,← entry,ih,numAt,
      SignWitness.Z.val_add,add_div]
    by_cases h : i = t.row <;> simp [rate,signed,h,SignWitness.Z.val,SignWitness.Z.zero]

theorem copy_at (u : SignWitness.Data) :
    array u.D (copy u.a) m z = u.array m z := by
  funext i j
  unfold array get copy SignWitness.Data.array SignWitness.Data.center atCol
  rw [List.getElem?_map]
  cases u.a[j.val]? with
  | none => exact copy_entry _ _ []
  | some c => exact copy_entry _ _ c

theorem agree {l : Batch} (u : SignWitness.Data)
    (ok : Ready m r z u.D (copy u.a) 0 l)
    (hm : 2 ≤ m) (hr : 3 ≤ r) (hl : l.length = height (m+1) z)
    (e : mass l = (unpack (copy u.a)).length)
    (b : (copy u.a).length = width z) : ArithmeticAgreement m r z (u.array m z) := by
  rw [← copy_at]
  exact ok.agreement hm hr hl e b

#print axioms copy_entry
#print axioms copy_at
#print axioms agree
end Erdos1020.Pocket.Fast
