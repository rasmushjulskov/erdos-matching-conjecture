import Erdos1020General.StampScope
import Erdos1020General.FastBag

/-! Exact checks against the actual, possibly reordered, coefficient list.
The verification can use a different mixed radix in each batch. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Pocket.Fast (Ticket Batch)
variable {m r i : ℕ} {a : Wire.Area} {w : Frame} {z : Region} {s : Point}

abbrev Palette := ℕ → Frac

def atTicket (p : Palette) (u : Ticket) : ℕ × Frac := (u.1,p u.2.2.toNat)

def rows (p : Palette) (l : Batch) : List Line := l.map (List.map (atTicket p))

noncomputable section

def compareRow (m : ℕ) (z : Region) (p : Palette) : List Ticket → Sheet w → Bool
  | [], [] => true
  | u::l, (v,q)::t =>
      let y := p u.2.2.toNat
      (v == sorted (wordAt (m+1) z u.1)) &&
        ready y && q.same (back w y) && compareRow m z p l t
  | _, _ => false

def compareList (m : ℕ) (z : Region) (p : Palette) : Batch → List (Result w) → Bool
  | [], [] => true
  | u::l, some a::t => compareRow m z p u a && compareList m z p l t
  | _, _ => false

def check (w : Frame) (a : Wire.Area) (z : Region) (p : Palette) (i : ℕ) (l : Batch) :=
  let v := sample a
  compareList v.1 z p l (((table w v.1 v.2 z).drop i).take l.length)

def Reads (a : Wire.Area) (z : Region) (p : Palette) (i : ℕ) (l : Batch) : Prop :=
  ∀ {m r}, 2 ≤ m → 3 ≤ r → Suits a z m r → ∀ f : Key → ℝ,
  ((program m r z f).drop i).take l.length =
    (rows p l).map (score (actual m r).flip (reversed Gate.bank) (coordinate m z f))

variable {p : Palette} {l : Batch}

theorem compare_row_ok {t : List Ticket} {b : Sheet w}
    (hm : 2 ≤ m) (hr : 3 ≤ r) (ok : compareRow m z p t b = true) (f : Key → ℝ) :
    Sheet.eval (actual m r) w f b =
      score (actual m r).flip (reversed Gate.bank) (coordinate m z f) (t.map (atTicket p)) := by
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
      have left : evalWord f (wordAt (m+1) z u.1) = coordinate m z f u.1 := by
        simp [coordinate,← at_decode,evalWord,decode,Function.comp_def]
      have h' := ih k
      simp only [Sheet.eval,score] at h' ⊢
      rw [val_cons,eval_sorted,g,left,h',List.map_cons,List.map_cons,List.sum_cons]
      rfl

theorem compare_list_ok {b : List (Result w)} {v : List ℝ}
    (hm : 2 ≤ m) (hr : 3 ≤ r) (ok : compareList m z p l b = true) (f : Key → ℝ)
    (ht : List.Forall₂ (Means (actual m r) w f) b v) :
    v = (rows p l).map (score (actual m r).flip (reversed Gate.bank) (coordinate m z f)) := by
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
        rw [← hx q rfl,compare_row_ok hm hr ok.1 f,ih ok.2]
        rfl

theorem section_rel {α β : Type} {R : α → β → Prop} {x : List α} {y : List β}
    (h : List.Forall₂ R x y) (i n : ℕ) :
    List.Forall₂ R ((x.drop i).take n) ((y.drop i).take n) := by
  induction h generalizing i n with
  | nil => simp
  | cons a _ ih =>
    cases i with
    | succ i => exact ih i n
    | zero =>
      cases n with
      | zero => exact .nil
      | succ n => exact .cons a (ih 0 n)

theorem check_ok (ok : check w a z p i l = true) : Reads a z p i l := by
  intro m r hm hr e f
  have g : compareList m z p l (((table w (sample a).1 (sample a).2 z).drop i).take l.length) = true := by
    have h : ∀ (b : List (Result w)),
        compareList m z p l b = compareList (sample a).1 z p l b := by
      intro b
      have g : ∀ (v : List Ticket) (c : Sheet w),
          compareRow m z p v c = compareRow (sample a).1 z p v c := by
        intro v
        induction v with
        | nil => intro c; cases c <;> rfl
        | cons u v ih =>
          intro c
          cases c with
          | nil => rfl
          | cons x c =>
            rcases x with ⟨x,y⟩
            simp only [compareRow,wordAt,e.1,ih]
      clear ok
      induction l generalizing b with
      | nil => cases b <;> rfl
      | cons u l ih =>
        cases b with
        | nil => rfl
        | cons x b => cases x <;> simp only [compareList,g,ih]
    rw [h]
    exact ok
  exact compare_list_ok hm hr g f (section_rel (e.2 w f) i _)

end

#print axioms compare_row_ok
#print axioms check_ok
end Erdos1020.Stamp
