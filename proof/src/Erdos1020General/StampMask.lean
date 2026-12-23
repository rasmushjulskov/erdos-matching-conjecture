import Erdos1020General.StampLedger

/-! Record which scalar cutoffs can occur in an interval of the row list.
Only the values read by those expressions must agree across presentations. -/

namespace Erdos1020.Stamp.Common
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Tape (unroll)
variable {a b : Wire.Area} {z v : Region} {s : Wire.Vars} {i j d n : ℕ}

structure Mask where
  edge : Bool
  variance : Bool
  rate : Bool
  exterior : Bool
  amplitude : Bool

def Mask.allows (c : Mask) : Wire.Key → Bool
  | .eLo | .eHi | .Cu | .Ju | .Vmax => c.edge
  | .vLo | .vHi => c.variance
  | .baseRate | .highRate => c.rate
  | .piMin | .awayMin => c.exterior
  | .amplitude => c.amplitude
  | _ => true

def Mask.uses (c : Mask) : Term Key → Bool
  | .arg (.name k) => c.allows k
  | .add a b | .sub a b | .mul a b | .div a b => c.uses a && c.uses b
  | .neg a | .pow a _ => c.uses a
  | _ => true

def Mask.covers (c : Mask) (l : List (Term Entry)) := l.all fun t => c.uses (unroll t)

def Mask.agree (c : Mask) (a : Wire.Area) (z : Region) (b : Wire.Area) (v : Region) :=
  ∀ k : Wire.Key, c.allows k = true → parameter a z k = parameter b v k

variable {c : Mask}

theorem Mask.number (e : c.agree a z b v) (s : Wire.Vars) {k : Scalar}
    (h : c.uses (.arg k) = true) : numeric s a z k = numeric s b v k := by
  rw [← formula_eq,← formula_eq]
  cases k with
  | name k => simp only [formula,e k (by exact h)]
  | rank => rfl
  | prob => rfl

theorem Mask.term (e : c.agree a z b v) (s : Wire.Vars) (f : Key → ℝ)
    {t : Term Key} (h : c.uses t = true) :
    value (numeric s a z) f t = value (numeric s b v) f t := by
  induction t with
  | arg => exact number e s h
  | _ => simp only [uses,Bool.and_eq_true] at h <;> simp_all only [value]

theorem Mask.rows (e : c.agree a z b v) (s : Wire.Vars) (f : Key → ℝ)
    {l : List (Term Entry)} (h : c.covers l = true) :
    l.map (Code.run s a z f) = l.map (Code.run s b v f) := by
  apply List.map_congr_left
  intro t ht
  rw [← Tape.unroll_eq,← Tape.unroll_eq]
  exact term e s f (List.all_eq_true.mp h _ ht)

noncomputable section

def TermsAt (a : Wire.Area) (z : Region) (i : ℕ) (l : List (Term Entry)) :=
  ∀ (s : Wire.Vars) (f : Key → ℝ),
    ((virtual a z s f).drop i).take l.length = l.map (Code.run s a z f)

variable {l : List (Term Entry)}

theorem TermsAt.sublist (h : TermsAt a z i l) (j n : ℕ) (within : j+n ≤ l.length) :
    TermsAt a z (i+j) ((l.drop j).take n) := by
  intro s f
  have g := congrArg (fun r : List ℝ => (r.drop j).take n) (h s f)
  simp only [List.drop_take,List.drop_drop,List.take_take,min_eq_left (show n ≤ l.length-j by omega)] at g
  simpa only [List.length_take,List.length_drop,min_eq_left (show n ≤ l.length-j by omega),
    List.map_take,List.map_drop] using g

theorem TermsAt.compare (h : TermsAt a z i l) (g : TermsAt b v j l)
    (len : l.length = n) (e : c.agree a z b v) (r : c.covers l = true) :
    EqualPart a z i b v j n := by
  intro s f
  rw [← len,h s f,g s f]
  exact Mask.rows e s f r

theorem TermsAt.partial_eq (h : TermsAt a z i l) (g : TermsAt b v j l)
    (e : c.agree a z b v) (within : d+n ≤ l.length)
    (r : c.covers ((l.drop d).take n) = true) :
    EqualPart a z (i+d) b v (j+d) n := by
  apply (h.sublist d n within).compare (g.sublist d n within) _ e r
  rw [List.length_take,List.length_drop,min_eq_left (by omega)]

theorem frontAt (a : Wire.Area) (z : Region) :
    TermsAt a z 0 (eqRows ++ Code.baseRows) := by
  intro s f
  rw [List.drop_zero,prefix_len,first]
  rfl

theorem coreAt (a : Wire.Area) (z : Region) : TermsAt a z (offset a z) baseData := by
  intro s f
  rw [base_len,core]

theorem traceAt (a : Wire.Area) (hz : marked z = true) :
    TermsAt a z 16 traceRows := by
  intro s f
  rw [middle_len,second a hz]

theorem endAt (a : Wire.Area) (hz : marked z = true) :
    TermsAt a z (offset a z + 2046) traceData := by
  intro s f
  rw [last a hz,List.take_of_length_le (by rw [List.length_map])]

end

#print axioms Mask.rows
#print axioms TermsAt.partial_eq
#print axioms frontAt
#print axioms coreAt
#print axioms traceAt
#print axioms endAt
end Erdos1020.Stamp.Common
