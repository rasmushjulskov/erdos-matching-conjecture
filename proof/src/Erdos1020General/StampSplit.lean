import Erdos1020General.StampLiteral

/-! A row with large polynomials can itself be divided into smaller proofs.
Only exact lengths and checked sublists are joined. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments
open Pocket.Fast (Batch Source Ticket)
variable {m r i j n b : ℕ} {a : Wire.Area} {z : Region} {p : Palette} {w : Frame}
  {l d : List Ticket} {x y : Sheet w}

noncomputable section

def pick (w : Frame) (a : Wire.Area) (z : Region) (i : ℕ) :=
  ((table w (sample a).1 (sample a).2 z)[i]?).join

def piece (m : ℕ) (z : Region) (p : Palette) (x : Sheet w) (i n : ℕ) (l : List Ticket) :=
  compareRow m z p l ((x.drop i).take n)

theorem compare_append (e : compareRow m z p l x = true)
    (h : compareRow m z p d y = true) :
    compareRow m z p (l++d) (x++y) = true := by
  induction l generalizing x with
  | nil =>
    cases x with
    | nil => exact h
    | cons => contradiction
  | cons u l ih =>
    cases x with
    | nil => contradiction
    | cons v x =>
      rcases v with ⟨v,q⟩
      simp only [compareRow,Bool.and_eq_true] at e
      simp only [List.cons_append,compareRow,Bool.and_eq_true]
      exact ⟨e.1,ih e.2⟩

theorem piece_join (e : piece m z p x i n l = true)
    (h : piece m z p x j b d = true) (eq : i+n = j) :
    piece m z p x i (n+b) (l++d) = true := by
  unfold piece
  rw [List.take_add,List.drop_drop,eq]
  exact compare_append e h

theorem single_drop {α : Type} {v : List α} {q : α}
    (h : v[i]? = some q) : (v.drop i).take 1 = [q] := by
  induction i generalizing v with
  | zero => cases v <;> simp_all
  | succ i ih =>
    cases v with
    | nil => contradiction
    | cons _ v => exact ih h

theorem from_pieces (e : piece (sample a).1 z p ((pick w a z i).getD []) 0 n l = true)
    (h : (pick w a z i).isSome = true) (len : ((pick w a z i).getD []).length = n) :
    check w a z p i [l] = true := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv,Option.getD_some] at len
  rw [piece,hv,Option.getD_some,List.drop_zero,List.take_of_length_le len.le] at e
  have g : (table w (sample a).1 (sample a).2 z)[i]? = some (some v) := by
    unfold pick at hv
    cases he : (table w (sample a).1 (sample a).2 z)[i]? with
    | none => rw [he] at hv; contradiction
    | some t =>
      rw [he] at hv
      exact congrArg some (show t = some v from hv)
  unfold check
  dsimp only [List.length]
  rw [single_drop g,compareList,e]
  rfl

end

#print axioms piece_join
#print axioms from_pieces
end Erdos1020.Stamp
