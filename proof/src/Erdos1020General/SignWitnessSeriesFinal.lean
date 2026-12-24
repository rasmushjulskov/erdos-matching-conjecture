import Erdos1020General.SignWitnessSeriesColumns

/-! Add exact integer contributions of polynomial rows in small chunks.
The distinguished positions 0 and 4 retain the original joint charge. -/

namespace Erdos1020.Slice.SignWitness.Replay.Series
open Erdos1020.Dyad

variable {n m i j u d s t : ℕ} {f : Values} {caps : Caps} {a b c : ℤ}

def subtotal (s t : ℕ) (caps : Caps) (f : Values) (i n : ℕ) : Erdos1020.Dyad.Score :=
  (List.range' i n).foldr (fun j z => (Score.cost s t (caps j) (f j)).add z) Score.zero

theorem subtotal_cons (s t : ℕ) (caps : Caps) (f : Values) (i n : ℕ) :
    subtotal s t caps f i (n+1) =
      (Score.cost s t (caps i) (f i)).add (subtotal s t caps f (i+1) n) :=
  rfl

theorem subtotal_add (s t : ℕ) (caps : Caps) (f : Values) (i n m : ℕ) :
    subtotal s t caps f i (n+m) =
      (subtotal s t caps f i n).add (subtotal s t caps f (i+n) m) := by
  induction n generalizing i with
  | zero =>
    rw [zero_add,Nat.add_zero]
    change _ = Score.zero.add _
    simp [Score.zero,Score.add]
  | succ n ih =>
    rw [Nat.succ_add,subtotal_cons,subtotal_cons,ih,score_assoc]
    simp only [add_assoc,add_comm 1]

theorem tail_eq (e : i+m ≤ n) :
    Score.tailCost s t (vec n caps) (part i m f) i = subtotal s t caps f i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [part_cons,Score.tailCost,List.zipIdx_cons,List.foldr_cons,Score.get,
      vec_get,get,ite_eq_left (by omega),subtotal_cons]
    exact congrArg (Score.add _) (ih (i := i+1) (by omega))

theorem subtotal_join (h : priced (subtotal s t caps f i n) a = true)
    (e : priced (subtotal s t caps f j m) b = true)
    (lo : i+n = j) (size : n+m = u) (amount : a+b = c) :
    priced (subtotal s t caps f i u) c = true := by
  subst j u c
  rw [subtotal_add,priced_eq h,priced_eq e]
  simp [priced,Score.add]

def heads (s t d : ℕ) (caps : Caps) (f : Values) (b : ℤ) :=
  (Score.main s t d (caps 4) (f 0) (f 4)).add
    (((subtotal s t caps f 1 3).add ⟨b,true⟩).scale d)

theorem final_eq (e : 5+m = n)
    (tail : priced (subtotal s t caps f 5 m) b = true)
    (head : priced (heads s t d caps f b) a = true) :
    Score.final s t d (vec n caps) (part 0 n f) = ⟨a,true⟩ := by
  have columns : part 0 n f =
      f 0 :: f 1 :: f 2 :: f 3 :: f 4 :: part 5 m f := by
    rw [← e,add_comm 5]; rfl
  have other : [f 1,f 2,f 3] = part 1 3 f := rfl
  rw [columns,Score.final,Score.get,vec_get,get,ite_eq_left (by omega),other,
    tail_eq (by omega),tail_eq (by omega),priced_eq tail]
  exact priced_eq head

#print axioms subtotal_join
#print axioms final_eq
end Erdos1020.Slice.SignWitness.Replay.Series
