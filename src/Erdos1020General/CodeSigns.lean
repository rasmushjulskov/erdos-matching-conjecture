import Erdos1020General.CodeReflexive

/-! The 130 optional scalar bounds refer only to eleven unchanged keys. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

open Dict

def keep : List Key :=
  [k0,k1,k4,k5,k6,k16,k17,k18,k19,k148,k164]

def ok (b : Bool) (qs : List Column) : Bool :=
  (priority b).all fun i => (rowAt qs i).all fun x => decide (x ∈ keep)

set_option maxHeartbeats 1500000 in
theorem chosen_base : ok false BulkWide.columns = true := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem chosen_star : ok true StarWide.columns = true := by decide +kernel

theorem kept {m : ℕ} (hm : ¬ m+1 ≤ 4) (z : Region) {i : ℕ}
    (hi : i ∈ priority (marked z)) {x : Key} (hx : x ∈ rowAt (order (m+1) z) i) :
    x ∈ keep := by
  have e : ok (marked z) (order (m+1) z) = true := by
    rw [order,ite_eq_right hm]
    cases marked z
    · exact chosen_base
    exact chosen_star
  rw [ok,List.all_eq_true] at e
  have f := e i hi
  rw [List.all_eq_true] at f
  exact of_decide_eq_true (f x hx)

theorem keep_eq {j : Key} (h : j ∈ keep) (v : Book n m r) :
    v.reduced.get j = v.get j := by
  simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · exact (show v.reduced.get k4 = 1*(1*(1*v.get k4)) by code_refl).trans (by simp)
  · exact (show v.reduced.get k5 = 1*(1*(1*v.get k5)) by code_refl).trans (by simp)
  · exact (show v.reduced.get k6 = 1*(1*(1*v.get k6)) by code_refl).trans (by simp)
  all_goals rfl

theorem column_eq (v : Book n m r) (hm : ¬ m+1 ≤ 4) {i : ℕ}
    (hi : i ∈ priority (marked z)) : v.reduced.column z i = v.column z i := by
  unfold Book.column
  congr 1
  apply List.map_congr_left
  intro j hj
  exact keep_eq (kept hm z hi hj) v

theorem flat_eq {f g : ℕ → List ℝ} (l : List ℕ) (h : ∀ i ∈ l, f i = g i) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h _ List.mem_cons_self,ih]
    exact fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem extra_eq (v : Book n m r) (hm : ¬ m+1 ≤ 4) :
    v.reduced.splice.extra z = v.extra z := by
  change v.reduced.extra z = _
  unfold Book.extra
  apply flat_eq
  intro i hi
  rw [Book.signPair,Book.signPair,column_eq v hm hi]

theorem margins_eq (v : Book n m r) :
    v.reduced.splice.margins z = v.margins z := by
  rw [Book.margins,Book.margins]
  split
  · rfl
  next h => rw [extra_eq v h]

#print axioms chosen_base
#print axioms chosen_star
#print axioms kept
#print axioms keep_eq
#print axioms column_eq
#print axioms extra_eq
#print axioms margins_eq
end Erdos1020.Slice.Traces.Moments.Code
