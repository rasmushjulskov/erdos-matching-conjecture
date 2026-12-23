import Erdos1020General.StampVirtual

/-! Reuse a checked comparison at all genuine parameter inputs, including
those outside the area that specified its formal scalar conventions. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Pocket.Fast (Ticket Batch)
variable {m r i j n d : ℕ} {a : Wire.Area} {w : Frame} {z : Region} {s : Point}
  {l u : Batch} {p : Palette}

noncomputable section

theorem row_any {t : List Ticket} {b : Sheet w}
    (hm : 2 ≤ m) (hr : 3 ≤ r) (ok : compareRow j z p t b = true) (f : Key → ℝ) :
    Sheet.eval (actual m r) w f b =
      score (actual m r).flip (reversed Gate.bank) (coordinate j z f) (t.map (atTicket p)) := by
  induction t generalizing b with
  | nil =>
    cases b with
    | nil => simp [Sheet.eval,score]
    | cons => contradiction
  | cons u t ih =>
    cases b with
    | nil => contradiction
    | cons x b =>
      rcases x with ⟨v,q⟩
      simp only [compareRow,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨rfl,h⟩,e⟩,k⟩ := ok
      have g := Ratio.eval_same (Gate.stable (actual_ok hm hr)) e
      rw [back_ok (actual_ok hm hr) (balance hm r) w h] at g
      have left : evalWord f (wordAt (j+1) z u.1) = coordinate j z f u.1 := by
        simp [coordinate,← at_decode,evalWord,decode,Function.comp_def]
      have h' := ih k
      simp only [Sheet.eval,score] at h' ⊢
      rw [val_cons,eval_sorted,g,left,h',List.map_cons,List.map_cons,List.sum_cons]
      rfl

theorem list_any {b : List (Result w)} {v : List ℝ}
    (hm : 2 ≤ m) (hr : 3 ≤ r) (ok : compareList j z p l b = true) (f : Key → ℝ)
    (ht : List.Forall₂ (Means (actual m r) w f) b v) :
    v = (rows p l).map (score (actual m r).flip (reversed Gate.bank) (coordinate j z f)) := by
  induction ht generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons => contradiction
  | @cons x y b v hx _ ih =>
    cases l with
    | nil => cases x <;> contradiction
    | cons u l =>
      cases x with
      | none => contradiction
      | some q =>
        rw [compareList,Bool.and_eq_true] at ok
        rw [← hx q rfl,row_any hm hr ok.1 f,ih ok.2]
        rfl

theorem ProofAt.of_check (h : check w a z p i l = true) : ProofAt a z p i l := by
  intro m r hm hr f
  exact list_any hm hr h f (section_rel (virtual_ok hm hr a w z f) i _)

theorem rates_actual (h : Wire.area m r = a)
    (p : Palette) (s : Point) (f : Key → ℝ) (l : Batch) (z : Region) :
    rates a z p s f l =
    (rows p l).map (score s.flip (reversed Gate.bank) (coordinate m z f)) := by
  have e := h.trans (sample_eq a).symm
  have g : coordinate m z f = coordinate (sample a).1 z f := by
    funext j
    simp only [coordinate,← at_decode,wordAt,same_products e]
  rw [rates,g]

theorem ProofAt.actual_rows (h : ProofAt a z p i l) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (e : Wire.area m r = a) (f : Key → ℝ) :
    ((program m r z f).drop i).take l.length =
      (rows p l).map (score (actual m r).flip (reversed Gate.bank) (coordinate m z f)) := by
  subst a
  rw [← actual_virtual,h hm hr f,rates_actual (m := m) (r := r) rfl]

def RowsAt (a : Wire.Area) (z : Region) (p : Palette) (i n : ℕ) (u : Batch) :=
  ProofAt a z p i u ∧ u.length = n

theorem RowsAt.of_check (h : check w a z p i l = true) (len : l.length = n) :
    RowsAt a z p i n l :=
  ⟨ProofAt.of_check h,len⟩

theorem RowsAt.join (h : RowsAt a z p i n l) (k : RowsAt a z p j d u)
    (e : i+n = j) : RowsAt a z p i (n+d) (l++u) :=
  ⟨ProofAt.join h.1 k.1 (by rw [h.2,e]),by rw [List.length_append,h.2,k.2]⟩

end
#print axioms ProofAt.of_check
#print axioms ProofAt.actual_rows
#print axioms RowsAt.join
end Erdos1020.Stamp
