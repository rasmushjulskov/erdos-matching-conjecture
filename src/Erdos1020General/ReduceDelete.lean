import Erdos1020General.ReduceField

/-! The plain lower field moment by deleting one uniformly chosen point. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

theorem mono_shift (p : List ℕ) {c : Fin n → ℝ} {X Y : Row n} {a d : ℝ}
    (e : ∀ i, power c i Y = power c i X+a*d^i) :
    monomial c p Y = Sampling.total (divide p)
      (fun z => a^z.2.length * d^z.2.sum * monomial c z.1 X) := by
  induction p with
  | nil => simp [monomial,divide]
  | cons i p ih =>
    rw [mono_cons,e,ih,add_mul,total_scale,total_scale,divide,total_append,total_map,total_map]
    congr 1
    · refine total_congr _ fun q _ => ?_
      rw [mono_cons]
      ring
    refine total_congr _ fun q _ => ?_
    rw [List.sum_cons,List.length_cons,pow_add,pow_succ]
    ring

theorem mono_add (c : Fin n → ℝ) (p : List ℕ) {i : Fin n} {X : Row n} (hi : i ∉ X) :
    monomial c p (insert i X) =
      Sampling.total (divide p) (fun z => c i^z.2.sum * monomial c z.1 X) := by
  have e : ∀ j, power c j (insert i X) = power c j X+1*c i^j := by
    intro j
    rw [power_insert hi,one_mul,add_comm]
  simpa only [one_pow,one_mul] using mono_shift p e

theorem mono_sub (hr : 1 ≤ r) (c : Fin n → ℝ) (p : List ℕ) {X : Row n}
    (hx : X.card = r) :
    nested (r-1) (monomial c p) X =
      Sampling.total (divide p) (fun z => ((-1:ℝ)^z.2.length / r) *
        monomial c (z.2.sum :: z.1) X) := by
  have e (i : Fin n) (hi : i ∈ X) :
      monomial c p (X.erase i) = Sampling.total (divide p)
        (fun z => (-1:ℝ)^z.2.length * c i^z.2.sum * monomial c z.1 X) := by
    refine mono_shift p fun j => ?_
    rw [power,power,sum_erase_eq_sub hi]
    ring
  rw [nested,delete_avg hr hx,sum_congr rfl e,sum_total X (divide p)
    (fun i z => (-1:ℝ)^z.2.length * c i^z.2.sum * monomial c z.1 X),
    div_eq_inv_mul,total_scale]
  refine total_congr _ fun t _ => ?_
  rw [← sum_mul,← mul_sum,mono_cons,power]
  ring

def Book.plainLower (v : Book n m r) (b : Charge) (p : List ℕ) :=
  Sampling.total (divide p) (fun a =>
    ((-1:ℝ)^a.2.length/r) * v.field .p b (a.2.sum :: a.1))

def Book.lowerKey (v : Book n m r) : Key → ℝ
  | .moment .o (.field b p) => v.plainLower b p
  | k => v.get k

def Book.lowerFields (v : Book n m r) := v.withKeys v.lowerKey

theorem Admissible.plainLower (h : Admissible u z) (b : Charge) (p : List ℕ) :
    u.book.plainLower b p = u.book.field .o b p := by
  let f := b.value m r u.G u.H
  have hr := h.frame.hr
  have a : ∀ X ∈ space r (Fin n), f X*nested (r-1) (monomial u.c p) X =
      Sampling.total (divide p) (fun t =>
        ((-1:ℝ)^t.2.length/r) * (f X*monomial u.c (t.2.sum :: t.1) X)) := by
    intro X hx
    rw [mono_sub (by omega : 1 ≤ r) u.c p (mem_powersetCard.mp hx).2,total_scale]
    exact total_congr _ fun _ _ => mul_left_comm _ _ _
  rw [row_field]
  change _ = avg (space r (Fin n)) (fun X => f X*nested (r-1) (monomial u.c p) X)
  rw [avg_congr a,avg_total (space r (Fin n)) (divide p)
    (fun X t => ((-1:ℝ)^t.2.length/r)*(f X*monomial u.c (t.2.sum :: t.1) X)),Book.plainLower]
  refine total_congr _ fun t _ => ?_
  rw [row_field,avg_mul_left]
  rfl

theorem Admissible.lowerFields (h : Admissible u z) : u.book.lowerFields = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.lowerKey
  split
  · exact h.plainLower _ _
  rfl

#print axioms mono_add
#print axioms mono_sub
#print axioms Admissible.lowerFields
end Erdos1020.Slice.Traces.Moments
