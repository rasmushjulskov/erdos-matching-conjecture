import Erdos1020General.SignWitnessDyadColumns

/-! Split Score.final at the actual constant and variance positions.
The result includes the exact integer upper bound and the ok bit. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad

abbrev Caps := ℕ → ℕ
variable {n m i j u d : ℕ} {f : Values} {caps : Caps} {a b c : ℤ}

def subtotal (caps : Caps) (f : Values) (i n : ℕ) : Erdos1020.Dyad.Score :=
  (List.range' i n).foldr (fun j s => (Score.cost 1 0 (caps j) (f j)).add s) Score.zero

theorem subtotal_cons (caps : Caps) (f : Values) (i n : ℕ) :
    subtotal caps f i (n+1) = (Score.cost 1 0 (caps i) (f i)).add (subtotal caps f (i+1) n) :=
  rfl

theorem score_assoc (x y z : Erdos1020.Dyad.Score) : (x.add y).add z = x.add (y.add z) := by
  simp only [Score.add,add_assoc,Bool.and_assoc]

theorem subtotal_add (caps : Caps) (f : Values) (i n m : ℕ) :
    subtotal caps f i (n+m) = (subtotal caps f i n).add (subtotal caps f (i+n) m) := by
  induction n generalizing i with
  | zero =>
    rw [zero_add,Nat.add_zero]
    change _ = Score.zero.add _
    simp [Score.zero,Score.add]
  | succ n ih =>
    rw [Nat.succ_add,subtotal_cons,subtotal_cons,ih,score_assoc]
    simp only [add_assoc,add_comm 1]

theorem tail_eq (e : i+m ≤ n) :
    Score.tailCost 1 0 (vec n caps) (part i m f) i = subtotal caps f i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [part_cons,Score.tailCost,List.zipIdx_cons,List.foldr_cons,Score.get,
      vec_get,get,ite_eq_left (by omega),subtotal_cons]
    exact congrArg (Score.add _) (ih (i := i+1) (by omega))

def priced (s : Erdos1020.Dyad.Score) (c : ℤ) := s.ok && decide (s.val = c)

theorem priced_eq {s : Erdos1020.Dyad.Score} (h : priced s c = true) : s = ⟨c,true⟩ := by
  cases s
  simp only [priced,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem subtotal_join (h : priced (subtotal caps f i n) a = true)
    (e : priced (subtotal caps f j m) b = true)
    (lo : i+n = j) (size : n+m = u) (amount : a+b = c) :
    priced (subtotal caps f i u) c = true := by
  subst j u c
  rw [subtotal_add,priced_eq h,priced_eq e]
  simp [priced,Score.add]

def heads (d : ℕ) (caps : Caps) (f : Values) (b : ℤ) :=
  (Score.main 1 0 d (caps 4) (f 0) (f 4)).add
    (((subtotal caps f 1 3).add ⟨b,true⟩).scale d)

theorem final_eq (e : 5+m = n)
    (tail : priced (subtotal caps f 5 m) b = true)
    (head : priced (heads d caps f b) a = true) :
    Score.final 1 0 d (vec n caps) (part 0 n f) = ⟨a,true⟩ := by
  have columns : part 0 n f =
      f 0 :: f 1 :: f 2 :: f 3 :: f 4 :: part 5 m f := by
    rw [← e,add_comm 5]; rfl
  have other : [f 1,f 2,f 3] = part 1 3 f := rfl
  rw [columns,Score.final,Score.get,vec_get,get,ite_eq_left (by omega),other,
    tail_eq (by omega),tail_eq (by omega),priced_eq tail]
  exact priced_eq head

#print axioms subtotal_join
#print axioms final_eq
end Erdos1020.Slice.SignWitness.Replay
