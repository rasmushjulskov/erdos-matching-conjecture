import Erdos1020General.PocketExact

/-! Each selected coefficient is the restriction of the real program to the chosen columns. -/

namespace Erdos1020.Pocket

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

theorem price_as {c : List ℕ} {x : Word × Frac} {y : ℕ × ℚ}
    (ok : unitPrice m r z c x = some y) (f : Key → ℝ) :
    restriction m z f c y.1 * y.2 =
      evalWord f x.1 * Frac.eval (actual m r) Gate.bank x.2 := by
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold priced at h
  dsimp only at h
  split at h
  · rename_i e; cases h
    simp only [keys,List.getElem?_toArray,List.getElem?_map] at e
    obtain ⟨j,hj,eq⟩ := Option.map_eq_some_iff.mp e
    simp only [restriction,keys,hj,Option.getD_some,fraction_cast,coordinate,← at_decode]
    rw [← eq,eval_sorted]
    simp [decode,evalWord,Function.comp_def]
  contradiction

theorem on_row {c : List ℕ} {x : Form} {y : Vector}
    (ok : x.mapM (unitPrice m r z c) = some y) (f : Key → ℝ) :
    dot (restriction m z f c) y = Form.eval (actual m r) Gate.bank f x :=
  congrArg List.sum (travel (fun _ _ q => price_as q f) ok)

theorem index {l : List α} {t : List β} {R : α → β → Prop} {x : α}
    (h : List.Forall₂ R l t) (e : l[i]? = some x) : ∃ v, t[i]? = some v ∧ R x v := by
  induction h generalizing i with
  | nil => simp at e
  | cons g _ ih =>
    cases i with
    | zero => simp at e; subst x; exact ⟨_,rfl,g⟩
    | succ i => exact ih e

theorem read_ok {c : List ℕ} {v : Vector} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (ok : read m r z c i = some v) (f : Key → ℝ) :
    (program m r z f)[i]? = some (dot (restriction m z f c) v) := by
  obtain ⟨p,e,h⟩ := Option.bind_eq_some_iff.mp ok
  have ep : (table m r z)[i]? = some (some p) := by
    cases t : (table m r z)[i]? <;> simp [t] at e
    exact congrArg some e
  obtain ⟨x,g,b⟩ := index (table_ok hm hr z f) ep
  rw [on_row h,b _ rfl,g]

open Certificate
variable {u : Setup ((m+1)*r-1) m r}

theorem attached (hm : 2 ≤ m) (hr : 3 ≤ r) (h : Admissible u z) :
    ∃ a : ℕ → ℝ, Valid a 6 (shapes (m+1) z) ∧ Align a 0 (program m r z u.book.get) := by
  obtain ⟨v,a⟩ := Dyad.as_vector (rowCount u.book z)
  refine ⟨readAt v,(h.feasible a).2,?_⟩
  rw [program_eq (show Wire.Space ((m+1)*r-1) m r from ⟨hm,hr,rfl⟩) u.book,h.reduced]
  exact a

#print axioms price_as
#print axioms on_row
#print axioms read_ok
#print axioms attached
end Erdos1020.Pocket
