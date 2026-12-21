import Erdos1020General.SymbolLibrary
import Erdos1020General.SymbolScalars
import Erdos1020General.TapeReady

/-! Verify the sparse row list computed by the arithmetic program. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

def sequence (k : ℕ) (z : Region) : List ℕ :=
  if k ≤ 4 then (if marked z then starBaseIDs else bulkBaseIDs)
  else if marked z then starWideIDs else bulkWideIDs

def products (k : ℕ) (z : Region) := (sequence k z).map letters

theorem decoded (k : ℕ) (z : Region) :
    (products k z).map decode = order k z := by
  unfold order products sequence
  split_ifs
  · exact starBase_words
  · exact bulkBase_words
  · exact starWide_words
  exact bulkWide_words

def wordAt (k : ℕ) (z : Region) (i : ℕ) : Word :=
  ((products k z)[i]?.getD [])

def column (k : ℕ) (z : Region) (i : ℕ) : Input :=
  some (Form.atom (sorted (wordAt k z i)))

theorem at_decode (k : ℕ) (z : Region) (i : ℕ) :
    decode (wordAt k z i) = rowAt (order k z) i := by
  rw [← decoded,rowAt,wordAt,List.getElem?_map]
  cases (products k z)[i]? <;> rfl

theorem column_ok (s : Point) (f : Key → ℝ) (i : ℕ) :
    Holds s Gate.bank f (column (m+1) z i) (coordinate m z f i) := by
  rw [column,Holds.some_iff,Form.eval_atom,eval_sorted,coordinate,← at_decode]
  simp [decode,evalWord,Function.comp_def]

/-- Result of collecting terms in every row. The count of unknown divisions
must be zero for this to return a list of coefficient forms. -/
def table (m r : ℕ) (z : Region) : List Input :=
  Tape.matrix (arithmetic (Wire.area m r) z) (column (m+1) z) m r z

noncomputable def actual (m r : ℕ) : Point :=
  let s := Wire.source m r
  ⟨s,(s.B-s.b)*s.m⟩

theorem table_ok (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) (f : Key → ℝ) :
    List.Forall₂ (Holds (actual m r) Gate.bank f) (table m r z) (program m r z f) :=
  Tape.matrix_ok (arithmetic_ok (s := actual m r) (Wire.safe hm hr) (Wire.area m r) z f)
    (column_ok _ _)

def assemble (l : List Input) : Option (List Form) := l.mapM id

theorem assemble_ok {s : Point} {D : Bank} {f : Key → ℝ}
    {l : List Input} {t : List ℝ} {a : List Form}
    (h : List.Forall₂ (Holds s D f) l t) (e : assemble l = some a) :
    a.map (Form.eval s D f) = t := by
  induction h generalizing a with
  | nil => simp [assemble] at e; simp [← e]
  | cons h ht ih =>
    simp only [assemble,List.mapM_cons,id,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at e
    obtain ⟨b,hb,c,hc,rfl⟩ := e
    rw [List.map_cons,h b hb,ih hc]

theorem rows_ok {l : List Form} (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region)
    (e : assemble (table m r z) = some l) (f : Key → ℝ) :
    l.map (Form.eval (actual m r) Gate.bank f) = program m r z f :=
  assemble_ok (table_ok hm hr z f) e

#print axioms decoded
#print axioms column_ok
#print axioms table_ok
#print axioms assemble_ok
#print axioms rows_ok
end Erdos1020.Symbolic
