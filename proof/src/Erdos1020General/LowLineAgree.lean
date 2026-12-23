import Erdos1020General.LowLineForms1
import Erdos1020General.LowLineForms2
import Erdos1020General.LowLineForms3
import Erdos1020General.LowLineForms4

/-! All shared tables agree with the frozen layout, stated for real points. -/

namespace Erdos1020.LowLine
open Symbolic Stamp.Archive Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem forms_ok : every formOk 0 1105 = true :=
  together (together formsPart1 formsPart2 rfl rfl) (together formsPart3 formsPart4 rfl rfl) rfl rfl

theorem firsts : first 0 < 1490 ∧ monomial (Low.numerPow (first 0)) = {} ∧
    (∀ j < 5, first (j+1) < 1490) ∧
    monomial (Low.numerPow (first 1)) = {m := 1} ∧ monomial (Low.numerPow (first 2)) = {r := 1} ∧
    monomial (Low.numerPow (first 3)) = {b := 1} ∧ monomial (Low.numerPow (first 4)) = {B := 1} ∧
    monomial (Low.numerPow (first 5)) = {g := 1} := by decide +kernel
theorem power_shapes : every powerShape 0 1490 = true := by decide +kernel
theorem row_shapes : every rowShape 0 514 = true := by decide +kernel
theorem gate_shapes : every gateShape 0 60 = true := by decide +kernel
theorem divs_ok : every divOk 0 1105 = true := by decide +kernel

variable {s : Point}

/-- The five coord of the table. -/
noncomputable def coord (s : Point) : ℕ → ℝ
  | 0 => s.m
  | 1 => s.r
  | 2 => s.b
  | 3 => s.B
  | _ => s.g

theorem place_zero (s : Point) : place s (first 0) = 1 := by
  rw [place,firsts.2.1]; simp [Power.atPoint]

theorem place_first (s : Point) {j : ℕ} (h : j < 5) : place s (first (j+1)) = coord s j := by
  obtain ⟨-,-,-,h1,h2,h3,h4,h5⟩ := firsts
  interval_cases j
  · rw [place,h1]; simp [Power.atPoint,coord]
  · rw [place,h2]; simp [Power.atPoint,coord]
  · rw [place,h3]; simp [Power.atPoint,coord]
  · rw [place,h4]; simp [Power.atPoint,coord]
  · rw [place,h5]; simp [Power.atPoint,coord]

/-- Case split behind the induction over powers. -/
theorem power_cases {k : ℕ} (h : k < 1490) : (∃ j < 6, k = first j) ∨
    (before k < 1490 ∧ (∃ j < 5, single k = first (j+1)) ∧ degree k = degree (before k)+1 ∧
      degree k ≤ 24 ∧ ∀ s, place s k = place s (before k)*place s (single k)) := by
  have a := every_at power_shapes h
  unfold powerShape at a
  split at a
  · rename_i e
    obtain ⟨j,hj,e⟩ := List.any_eq_true.mp e
    exact .inl ⟨j,List.mem_range.mp hj,(Nat.eq_of_beq_eq_true e).symm⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq,Nat.ble_eq] at a
    obtain ⟨a1,⟨⟨a2,a3⟩,a4⟩,a5⟩ := a
    obtain ⟨j,hj,e⟩ := List.any_eq_true.mp a5
    refine .inr ⟨a2,⟨j,List.mem_range.mp hj,(Nat.eq_of_beq_eq_true e).symm⟩,
      Nat.eq_of_beq_eq_true a3,a4,fun s => ?_⟩
    rw [place,a1,Power.at_join]; rfl

theorem form_ok {i : ℕ} (h : i < 1105) : Low.numerRows i = (form i).terms ∧ (form i).Within 1490 := by
  have a := every_at forms_ok h
  simp only [formOk,force_eq] at a
  exact Form.agrees_ok a

theorem gate_ok {j : ℕ} (h : j < 60) (used : gateSize j ≠ 0) : (gate j).Within 1490 ∧
    ∀ s, P.eval s (entry (reversed Gate.bank) j) = (gate j).value (place s) := by
  have a := every_at gate_shapes h
  simp only [gateShape,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨a1,a2⟩ := a.resolve_left fun e => used (Nat.eq_of_beq_eq_true e)
  have w := Form.closed_ok a1
  exact ⟨w,fun s => by rw [a2]; exact Form.eval_terms s _ (fun _ _ => rfl) _ w⟩

/-- The gates of a row, with enough steps for every row. -/
def row (q : ℕ) : List ℕ := rowList 16 q

theorem rowList_size : ∀ {f q : ℕ}, q < 514 → rowSize q ≤ f → ∀ {g}, rowSize q ≤ g →
    rowList f q = rowList g q := by
  intro f
  induction f with
  | zero =>
    intro q _ h g _
    cases g with
    | zero => rfl
    | succ g => rw [rowList,rowList,show rowSize q = 0 by omega]; rfl
  | succ f ih =>
    intro q hq h g h'
    have a := every_at row_shapes hq
    simp only [rowShape,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at a
    rcases a with e | ⟨⟨⟨⟨a1,a2⟩,-⟩,-⟩,-⟩
    · cases g with
      | zero => rw [rowList,rowList,e]; rfl
      | succ g => rw [rowList,rowList,e]; rfl
    · cases g with
      | zero => omega
      | succ g => rw [rowList,rowList,ih (by omega) (by omega) (by omega : rowSize (rowTail q) ≤ g)]

theorem row_cases {q : ℕ} (h : q < 514) : row q = [] ∨ (rowTail q < q ∧ rowHead q < 60 ∧
    gateSize (rowHead q) ≠ 0 ∧ row q = rowHead q :: row (rowTail q)) := by
  have a := every_at row_shapes h
  simp only [rowShape,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at a
  rcases a with e | ⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩
  · left; rw [row,rowList,e]; rfl
  · right
    refine ⟨a1,a4,by omega,?_⟩
    have n : Nat.beq (rowSize q) 0 = false := by
      rw [Bool.eq_false_iff]; intro e; have := Nat.eq_of_beq_eq_true e; omega
    rw [row,rowList,n,row,rowList_size (f := 15) (g := 16) (by omega) (by omega) (by omega)]

theorem coefficient_eq {i : ℕ} (h : i < 1105) :
    coefficient Low.layout.palette i = unpack 1490 (fun i => monomial (Low.numerPow i))
      Low.numerRows Low.divs i := by
  simp only [Low.layout,Low.numer,restoreLinear,vec_map,vec_zip,coefficient,vec_get]
  rw [Slice.SignWitness.Replay.get,ite_eq_left h]
  simp only [unpack,powerAt,vec_get]

/-- Every coefficient is a linear form times the inverse of one tabulated row. -/
theorem coefficient_value {i : ℕ} (h : i < 1105) (s : Point) : rowOf i < 514 ∧
    Frac.eval s (reversed Gate.bank) (coefficient Low.layout.palette i) =
      (form i).value (place s) * (den s (reversed Gate.bank) (row (rowOf i)))⁻¹ := by
  have a := every_at divs_ok h
  simp only [divOk,Bool.and_eq_true,Nat.blt_eq] at a
  refine ⟨a.1,?_⟩
  obtain ⟨f,w⟩ := form_ok h
  rw [coefficient_eq h,unpack,Frac.eval,← sameList_ok a.2,div_eq_mul_inv]
  dsimp only
  rw [f,← Form.eval_terms s _ (fun k hk => ?_) _ w]
  · rfl
  · rw [Slice.SignWitness.Replay.get,ite_eq_left hk]

#print axioms power_cases
#print axioms gate_ok
#print axioms row_cases
#print axioms coefficient_value
end Erdos1020.LowLine
