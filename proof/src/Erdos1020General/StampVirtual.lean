import Erdos1020General.StampColumns

/-! A symbolic row identity holds on the full safe parameter domain.
The chosen presentation controls only the formal cutoffs, column order,
and list of additional inequalities. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Pocket.Fast (Ticket Batch)
variable {m r i j : ℕ} {a : Wire.Area} {w : Frame} {z : Region} {s : Point}
  {l u : Batch} {p : Palette}

noncomputable section

def virtual (a : Wire.Area) (z : Region) (s : Wire.Vars) (f : Key → ℝ) :=
  let t := Code.run s a z f
  eqRows.map t ++ baseRows.map t ++
    (if marked z then traceRows.map t else []) ++ bounds (sample a).1 (sample a).2 z f ++
    baseData.map t ++ (if marked z then traceData.map t else [])

theorem virtual_ok (hm : 2 ≤ m) (hr : 3 ≤ r) (a : Wire.Area)
    (w : Frame) (z : Region) (f : Key → ℝ) :
    List.Forall₂ (Means (actual m r) w f) (table w (sample a).1 (sample a).2 z)
      (virtual a z (Wire.source m r) f) := by
  rw [table,sample_eq]
  have h := arithmetic_ok (u := actual m r) (Wire.safe hm hr) w a z f
  exact Tape.concat (Tape.concat (Tape.concat (Tape.concat
    (Tape.concat (Tape.compiled h Tape.eqRowsOut_ok) (Tape.compiled h Tape.baseRowsOut_ok))
    (Tape.skipIf (marked z) (Tape.compiled h Tape.traceRowsOut_ok)))
    (Tape.supplement_ok h (column_ok _ _ _))) (Tape.compiled h Tape.baseDataOut_ok))
    (Tape.skipIf (marked z) (Tape.compiled h Tape.traceDataOut_ok))

def rates (a : Wire.Area) (z : Region) (p : Palette) (s : Point) (f : Key → ℝ) (u : Batch) :=
  (rows p u).map (score s.flip (reversed Gate.bank) (coordinate (sample a).1 z f))

def ProofAt (a : Wire.Area) (z : Region) (p : Palette) (i : ℕ) (u : Batch) : Prop :=
  ∀ {m r}, 2 ≤ m → 3 ≤ r → ∀ f : Key → ℝ,
    ((virtual a z (Wire.source m r) f).drop i).take u.length = rates a z p (actual m r) f u

theorem ProofAt.join (h : ProofAt a z p i l) (g : ProofAt a z p j u)
    (e : i+l.length = j) : ProofAt a z p i (l++u) := by
  subst j
  intro m r hm hr f
  simp only [List.length_append,List.take_add,List.drop_drop,h hm hr f,g hm hr f,
    rates,rows,List.map_append]

theorem ProofAt.take (h : ProofAt a z p i l) (n : ℕ) : ProofAt a z p i (l.take n) := by
  intro m r hm hr f
  have e := congrArg (List.take n) (h hm hr f)
  simpa only [List.length_take,List.take_take,rates,rows,List.map_take] using e

theorem ProofAt.drop (h : ProofAt a z p i l) (n : ℕ) : ProofAt a z p (i+n) (l.drop n) := by
  intro m r hm hr f
  have e := congrArg (List.drop n) (h hm hr f)
  simpa only [List.length_drop,List.drop_take,List.drop_drop,rates,rows,List.map_drop] using e

theorem actual_virtual (m r : ℕ) (z : Region) (f : Key → ℝ) :
    virtual (Wire.area m r) z (Wire.source m r) f = program m r z f := by
  have e := (sample_eq (Wire.area m r)).symm
  have b : bounds (sample (Wire.area m r)).1 (sample (Wire.area m r)).2 z f =
      bounds m r z f := by
    simp only [bounds,(patterns e).1,same_fees e,coordinate,← at_decode,wordAt,same_products e]
  simp only [virtual,program,b]

end

#print axioms virtual_ok
#print axioms ProofAt.join
#print axioms ProofAt.take
#print axioms ProofAt.drop
#print axioms actual_virtual
end Erdos1020.Stamp
