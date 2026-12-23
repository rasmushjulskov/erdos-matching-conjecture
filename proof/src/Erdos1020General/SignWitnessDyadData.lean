import Erdos1020General.SignWitnessDyadArray

/-! Transport a verified Dyad score to the original SignData structure.
All entries of the array are exact rational functions at the actual
parameters. Only the proof of the box inequality uses error enclosures. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad Erdos1020.Symbolic Erdos1020.Domains
open Traces.Moments Certificate

variable {m r : ℕ} {z : Region} {l : Layout} {p : Spot}
    {T : Erdos1020.Dyad.Table} {b : ByteArray}

theorem anchors (k r : ℕ) (z : Region) :
    1 ≤ majorant k r z (constIdx z) ∧ 1 ≤ majorant k r z (varIdx z) := by
  have e : 1 ≤ (fees k r z)[0]?.getD 0 ∧ 1 ≤ (fees k r z)[4]?.getD 0 := by
    unfold fees
    split_ifs <;> try decide +kernel
    all_goals cases z <;> decide +kernel
  unfold majorant feeAt constIdx varIdx
  exact ⟨by exact_mod_cast e.1,by exact_mod_cast e.2⟩

theorem finite_box {y : Fin (width z) → ℝ}
    (bnd : ∀ j, |y j| ≤ majorant (m+1) r z j) (j : ℕ) (h : j < width z) :
    |readAt y j| ≤ (Score.get (costs (Wire.area m r) z) j : ℝ) := by
  rw [costs_eq,Score.get,List.getElem?_toArray,readAt,dite_eq_left h]
  exact bnd ⟨j,h⟩

theorem Separates.data (s : Separates m r z l) (hr : 3 ≤ r)
    (cols : l.cols.size = width z) : Nonempty (SignData m r z (layoutArray m r z l)) := by
  obtain ⟨w,fac,neg⟩ := s
  refine ⟨{
    R := 0, S := 0, T := 0
    x := point, y := point, t := point, mult := combine
    w := fun i => constant (w i)
    A := fun i j => constant (layoutArray m r z l i j)
    eps := fun _ _ => 0
    hx := fun i => Fin.elim0 i
    ht := fun i => Fin.elim0 i
    hm := compat
    ha := by intro i j; simp [constant]
    factors := by simp only [eval,constant]; exact fac
    caps := Traces.Pencil.Calc.Caps.checked m hr z
    test := ?_ }⟩
  rw [← Erdos1020.Dyad.floor_eq]
  have low : 1/(denominator (Wire.area m r) z:ℝ) ≤ 1 := by
    exact div_le_one_of_le₀ (by exact_mod_cast den_pos (Wire.area m r) z) (by positivity)
  have anchor := anchors (m+1) r z
  apply accept_box (separate z) _ anchor.1 (low.trans anchor.2)
  · intro y one variance fees
    have e := neg (readAt y) ((readAt.fin y (constIdx z)).trans one)
      (variance.trans_eq (readAt.fin y (varIdx z)).symm) (finite_box fees)
    rw [array_sum cols] at e
    exact e
  intro j
  unfold majorant feeAt
  positivity

theorem Matches.data (c : Matches p.area z T) (pt : Encoded p m r) (hr : 3 ≤ r)
    (ok : (T.read p b).passes = true) : Nonempty (SignData m r z (layoutArray m r z T.layout)) :=
  (c.sign pt ok).data hr c.columns

theorem Matches.numeric (c : Matches p.area z T) (pt : Encoded p m r) (hr : 3 ≤ r)
    (ok : (T.read p b).passes = true)
    (e : ArithmeticAgreement m r z (layoutArray m r z T.layout)) : Numeric z (m+1) r :=
  ⟨_,e,c.data pt hr ok⟩

#print axioms anchors
#print axioms Separates.data
#print axioms Matches.data
#print axioms Matches.numeric
end Erdos1020.Slice.SignWitness.Replay
