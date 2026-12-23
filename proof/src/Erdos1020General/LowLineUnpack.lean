import Erdos1020General.LowLineAgree
import Erdos1020General.LowLineColumns

/-! The packed columns are the columns of the frozen layout. -/

namespace Erdos1020.LowLine
open Symbolic Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def rowsOf : ℕ → ℕ → List ℕ := fun n => Nat.rec (motive := fun _ => ℕ → List ℕ)
  (fun _ => []) (fun _ go x => force (Nat.mod x 4096) fun a => a :: force (Nat.shiftRight x 12) go) n

noncomputable def bunches : ℕ → ℕ → List Bunch := fun n =>
  Nat.rec (motive := fun _ => ℕ → List Bunch) (fun _ => [])
    (fun _ go x => force (Nat.mod x 4096) fun a => force (Nat.mod (Nat.shiftRight x 12) 4096) fun c =>
      force (Nat.shiftRight x 24) fun x => ⟨a,rowsOf c x⟩ ::
        force (Nat.shiftRight x (Nat.mul 12 c)) go) n

noncomputable def columns (j : ℕ) : List Bunch := bunches (columnSize j) (columnWord j)

noncomputable def sameNat : List ℕ → List ℕ → Bool := fun l =>
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun r => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) r)
    (fun a _ go r => List.rec (motive := fun _ => Bool) false (fun b r _ => Nat.beq a b && go r) r) l

theorem sameNat_ok : ∀ {l r : List ℕ}, sameNat l r = true → l = r
  | [],[],_ => rfl
  | a::l,b::r,h => by
    have h : (Nat.beq a b && sameNat l r) = true := h
    rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1,sameNat_ok h.2]
  | [],_::_,h => by cases h
  | _::_,[],h => by cases h

noncomputable def sameBunch : List Bunch → List Bunch → Bool := fun l =>
  List.rec (motive := fun _ => List Bunch → Bool)
    (fun r => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) r)
    (fun a _ go r => List.rec (motive := fun _ => Bool) false
      (fun b r _ => (Nat.beq a.id b.id && sameNat a.rows b.rows) && go r) r) l

theorem sameBunch_ok : ∀ {l r : List Bunch}, sameBunch l r = true → l = r
  | [],[],_ => rfl
  | ⟨a,u⟩::l,⟨b,v⟩::r,h => by
    have h : ((Nat.beq a b && sameNat u v) && sameBunch l r) = true := h
    rw [Bool.and_eq_true,Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1.1,sameNat_ok h.1.2,sameBunch_ok h.2]
  | [],_::_,h => by cases h
  | _::_,[],h => by cases h

noncomputable def columnOk (j : ℕ) : Bool := sameBunch (columns j) (Stamp.Archive.Low.cols j)

theorem columns0 : every columnOk 0 43 = true := by decide +kernel
theorem columns1 : every columnOk 43 43 = true := by decide +kernel
theorem columns2 : every columnOk 86 43 = true := by decide +kernel
theorem columns3 : every columnOk 129 43 = true := by decide +kernel
theorem columns4 : every columnOk 172 43 = true := by decide +kernel
theorem columns5 : every columnOk 215 43 = true := by decide +kernel
theorem columns6 : every columnOk 258 43 = true := by decide +kernel
theorem columns7 : every columnOk 301 43 = true := by decide +kernel
theorem columns8 : every columnOk 344 43 = true := by decide +kernel
theorem columns9 : every columnOk 387 43 = true := by decide +kernel
theorem columns10 : every columnOk 430 43 = true := by decide +kernel
theorem columns11 : every columnOk 473 43 = true := by decide +kernel
theorem columns12 : every columnOk 516 43 = true := by decide +kernel
theorem columns13 : every columnOk 559 43 = true := by decide +kernel

theorem columns_ok : every columnOk 0 602 = true :=
  (together (together (together columns0 (together columns1 columns2 rfl rfl) rfl rfl) (together (together columns3 columns4 rfl rfl) (together columns5 columns6 rfl rfl) rfl rfl) rfl rfl) (together (together columns7 (together columns8 columns9 rfl rfl) rfl rfl) (together (together columns10 columns11 rfl rfl) (together columns12 columns13 rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem columns_eq {j : ℕ} (h : j < 602) : columns j = Stamp.Archive.Low.cols j :=
  sameBunch_ok (every_at columns_ok h)

#print axioms columns_eq
end Erdos1020.LowLine
