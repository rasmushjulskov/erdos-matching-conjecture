import Std

/-! A structurally recursive merge and sort. The permutation proof does not depend on the comparison. -/

namespace Erdos1020.Symbolic
variable {α : Type}

namespace Sequence

def interleave (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, x::l, y::r =>
    if le x y then x :: interleave le n l (y::r)
    else y :: interleave le n (x::l) r

def merge (l r : List α) (le : α → α → Bool) :=
  interleave le (l.length+r.length) l r

def order (le : α → α → Bool) : Nat → List α → List α
  | 0, l => l
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::l =>
    let p := (x::y::l).splitAt ((l.length+3)/2)
    merge (order le n p.1) (order le n p.2) le

def sort (l : List α) (le : α → α → Bool) := order le l.length l

theorem interleave_perm (le : α → α → Bool) (n : Nat) (l r : List α) :
    (interleave le n l r).Perm (l ++ r) := by
  induction n generalizing l r with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons x l =>
      cases r with
      | nil => simp [interleave]
      | cons y r =>
        rw [interleave]
        split
        · exact List.Perm.cons _ (ih _ _)
        exact (List.Perm.cons y (ih (x::l) r)).trans List.perm_middle.symm

theorem merge_perm (le : α → α → Bool) {l r : List α} :
    (merge l r le).Perm (l ++ r) := interleave_perm _ _ _ _

theorem order_perm (le : α → α → Bool) (n : Nat) (l : List α) :
    (order le n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    match l with
    | [] => exact List.Perm.refl _
    | [_] => exact List.Perm.refl _
    | x::y::l =>
      rw [order]
      apply (merge_perm le).trans
      apply ((ih _).append (ih _)).trans
      simp [List.splitAt_eq]

theorem sort_perm (l : List α) (le : α → α → Bool) : (sort l le).Perm l :=
  order_perm _ _ _

theorem repeated : sort [3,0,9,2,2,1,7] (fun i j => decide (i ≤ j)) = [0,1,2,2,3,7,9] := by
  decide +kernel

end Sequence

#print axioms Sequence.merge_perm
#print axioms Sequence.sort_perm
#print axioms Sequence.repeated
end Erdos1020.Symbolic
