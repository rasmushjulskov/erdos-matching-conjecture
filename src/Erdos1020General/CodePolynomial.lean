import Erdos1020General.CodeProgram

/-! Expand the arithmetic syntax as a list of priced monomials. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

/-- Terms are kept separate, even when two contributions cancel. -/
abbrev Poly := List (Column × ℝ)

def word (f : Key → ℝ) (w : Column) := (w.map f).prod

theorem word_append (f : Key → ℝ) (w t : Column) :
    word f (w++t) = word f w * word f t := by
  simp only [word,List.map_append,List.prod_append]

theorem word_perm {w t : Column} (f : Key → ℝ) (h : w.Perm t) :
    word f w = word f t := (h.map f).prod_eq

namespace Poly

def val (f : Key → ℝ) (p : Poly) :=
  (p.map fun (w,b) => b * word f w).sum

def const (c : ℝ) : Poly := [([],c)]

def scalar (a : ℝ) (p : Poly) : Poly :=
  p.map fun (w,b) => (w,a*b)

def prod (p q : Poly) : Poly :=
  p.flatMap fun (u,a) => q.map fun (w,b) => (u++w,a*b)

def power (p : Poly) : ℕ → Poly
  | 0 => const 1
  | d+1 => prod (power p d) p

variable (f : Key → ℝ) (a : ℝ) (p q : Poly)

theorem val_const : val f (const a) = a := by simp [val,word,const]

theorem val_scalar : val f (scalar a p) = a * val f p := by
  induction p with
  | nil => simp [val,scalar]
  | cons h t ih =>
    rcases h with ⟨w,b⟩
    simp only [val,scalar,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add,mul_assoc]

theorem val_append : val f (p++q) = val f p + val f q := by
  simp only [val,List.map_append,List.sum_append]

theorem val_row (u : Column) :
    val f (q.map fun (w,b) => (u++w,a*b)) = (a * word f u) * val f q := by
  induction q with
  | nil => simp [val]
  | cons h t ih =>
    rcases h with ⟨w,b⟩
    simp only [val,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add,word_append]
    ring

theorem val_prod : val f (prod p q) = val f p * val f q := by
  induction p with
  | nil => simp [val,prod]
  | cons h t ih =>
    rcases h with ⟨w,b⟩
    rw [show prod ((w,b)::t) q =
      (q.map fun (s,c) => (w++s,b*c)) ++ prod t q from rfl, val_append,val_row,ih]
    simp only [val,List.map_cons,List.sum_cons,add_mul]

theorem val_power (d : ℕ) : val f (power p d) = (val f p)^d := by
  induction d with
  | zero => rw [power,val_const,pow_zero]
  | succ d ih => rw [power,val_prod,ih,pow_succ]

end Poly

/-- All denominators in the checked code are scalar. Use the zero assignment to
read them. A later support proof verifies this choice for every division. -/
def expand {K : Type} (s : Scalar → ℝ) (v : K → Poly) : Term K → Poly
  | .atom x => v x
  | .arg a => Poly.const (s a)
  | .zero => Poly.const 0
  | .one => Poly.const 1
  | .nat n => Poly.const n
  | .add a b => expand s v a ++ expand s v b
  | .sub a b => expand s v a ++ Poly.scalar (-1) (expand s v b)
  | .mul a b => Poly.prod (expand s v a) (expand s v b)
  | .neg a => Poly.scalar (-1) (expand s v a)
  | .pow a d => Poly.power (expand s v a) d
  | .div a b => Poly.scalar (Poly.val (fun _ => 0) (expand s v b))⁻¹ (expand s v a)

def letter (x : Key) : Poly := [([x],1)]

def replace (s : Scalar → ℝ) (a : Entry) := expand s letter a.expr

def expanded (s : Scalar → ℝ) (a : Term Entry) := expand s (replace s) a

#print axioms word_perm
#print axioms Poly.val_prod
#print axioms Poly.val_power
end Erdos1020.Slice.Traces.Moments.Code
