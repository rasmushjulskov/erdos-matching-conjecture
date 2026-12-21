import Erdos1020General.RuleBoundary

/-! Recover each conditional feature and its two field moments from the deletion law. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Setup.row (u : Setup n m r) (a : Tag) (p : List ℕ) (X : Row n) :=
  let f := monomial u.c p
  match a with
  | .p => f X
  | .o => nested (r-1) f X
  | .g => ind u.G X * f X
  | .w => nested (r-1) u.H X * f X
  | .t => upperTest m r u.G u.H X * f X
  | .v => (ind u.G X - nested (r-1) u.H X) * f X
  | .d => (1 - ind u.G X) * f X
  | .h => nested (r-1) (fun Y => u.H Y * f Y) X
  | .q => nested (r-1) (fun Y => (1-u.H Y) * f Y) X

theorem row_avg (u : Setup n m r) (a : Tag) (p : List ℕ) {X : Row n}
    (hx : X ∈ space r (Fin n)) :
    avg (layer (r-1) X) (fun Y => a.value m r u.G u.H X Y * monomial u.c p (a.choose X Y)) =
      u.row a p X := by
  have ne := powersetCard_nonempty.mpr (show r-1 ≤ X.card by
    rw [(mem_powersetCard.mp hx).2]; omega)
  cases a <;> simp only [Tag.value,Tag.lower,Tag.choose,Bool.false_eq_true,↓reduceIte,
    Setup.row,Score,upperTest,blend,nested,avg_mul_right,avg_const ne,
    avg_sub,avg_add,avg_mul_left,one_mul]

theorem row_mean (u : Setup n m r) (a : Tag) (p : List ℕ) :
    u.book.raw a p = mean r (u.row a p) :=
  avg_congr fun _ hx => row_avg u a p hx

theorem row_product (u : Setup n m r) (a : Tag) (p : List ℕ) (f : Row n → ℝ) :
    JointAvg r (fun X Y => a.value m r u.G u.H X Y *
      (f X * monomial u.c p (a.choose X Y))) = ip r f (u.row a p) := by
  refine avg_congr fun X hx => ?_
  rw [← row_avg _ _ _ hx,← avg_mul_left]
  exact avg_congr fun _ _ => mul_left_comm _ _ _

theorem row_field (u : Setup n m r) (a : Tag) (b : Charge) (p : List ℕ) :
    u.book.field a b p = ip r (b.value m r u.G u.H) (u.row a p) := row_product u a p _

theorem row_square (u : Setup n m r) (a : Tag) (b d : Charge) :
    u.book.square a b d = ip r (fun X => b.value m r u.G u.H X * d.value m r u.G u.H X)
      (u.row a []) := by
  rw [← row_product _ _ _ _,read_square]
  simp [monomial]

def Mode.tag : Mode → Tag
  | .plain => .p
  | .hit => .h
  | .tested => .t

def coded (i : Fin 12) := (code i).1.tag

theorem code_row (u : Setup n m r) (i : Fin 12) :
    u.row (coded i) (code i).2 = jointRows m r u.G u.H i := by
  rw [jointRows,← code_eq,coded]
  change _ = ((code i).1.toDirection (monomial u.c (code i).2)).onRow m r u.G u.H
  cases (code i).1 <;> rfl

theorem code_mean (u : Setup n m r) (i : Fin 12) :
    u.book.raw (coded i) (code i).2 = mean r (jointRows m r u.G u.H i) := by
  rw [row_mean,code_row]

theorem code_field (u : Setup n m r) (i : Fin 12) (b : Charge) :
    u.book.field (coded i) b (code i).2 =
      ip r (b.value m r u.G u.H) (jointRows m r u.G u.H i) := by
  rw [row_field,code_row]

theorem mono_single (c : Fin n → ℝ) (j : ℕ) :
    monomial c [j] = power c j := by ext; simp [monomial]

theorem row_one (u : Setup n m r) :
    u.row .p [] = (fun _ => 1) ∧ u.row .g [] = ind u.G ∧
    u.row .w [] = nested (r-1) u.H ∧ u.row .t [] = upperTest m r u.G u.H := by
  simp [funext_iff,Setup.row,monomial]

theorem row_hit_pow (u : Setup n m r) (p : List ℕ) :
    u.row .h p = nested (r-1) (fun Y => u.H Y * monomial u.c p Y) := rfl

#print axioms row_avg
#print axioms row_mean
#print axioms row_field
#print axioms row_square
#print axioms code_row
#print axioms code_mean
#print axioms code_field
end Erdos1020.Slice.Traces.Moments
