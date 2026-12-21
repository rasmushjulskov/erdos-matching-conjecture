import Erdos1020General.CodeScanLast

/-! Combine all terms at their stated column positions, without any sparsity assumption. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

namespace Poly

def Listed (xs : List Column) (p : Poly) :=
  ∀ e ∈ p, ∃ t ∈ xs, e.1.Perm t

def index (xs : List Column) (w : Column) :=
  xs.findIdx fun t => decide (w.Perm t)

variable {xs : List Column} {p q : Poly} {w : Column} {d : ℕ}

theorem locate (h : ∃ t ∈ xs, w.Perm t) :
    index xs w < xs.length ∧ w.Perm (rowAt xs (index xs w)) := by
  let pred := fun t => decide (w.Perm t)
  have ex : ∃ t ∈ xs, pred t := by simpa [pred] using h
  have b := List.findIdx_lt_length_of_exists ex
  have g : pred xs[xs.findIdx pred] := List.findIdx_getElem (w := b)
  refine ⟨b,?_⟩
  change w.Perm (rowAt xs (xs.findIdx pred))
  rw [rowAt,List.getElem?_eq_getElem b,Option.getD_some]
  exact of_decide_eq_true g

/-- Each contribution goes to one column, even if a presentation repeats one. -/
def coefficient (xs : List Column) (p : Poly) (i : ℕ) :=
  (p.map fun (w,b) => if index xs w = i then b else 0).sum

theorem single (h : ∃ t ∈ xs, w.Perm t) (hd : xs.length = d)
    (a : ℝ) (f : Key → ℝ) :
    (∑ i : Fin d, (if index xs w = i.val then a else 0) *
        word f (rowAt xs i.val)) = a * word f w := by
  obtain ⟨b,e⟩ := locate h
  let j : Fin d := ⟨index xs w,hd ▸ b⟩
  rw [sum_eq_single j]
  · change (if index xs w = index xs w then a else 0) * _ = _
    rw [ite_eq_left rfl,word_perm f e]
  · intro i _ ne
    have d : index xs w ≠ i.val := fun r => ne (Fin.ext r.symm)
    rw [ite_eq_right d,zero_mul]
  · simp

theorem Listed.eval (h : Listed xs p) (hd : xs.length = d) (f : Key → ℝ) :
    (∑ i : Fin d, coefficient xs p i.val * word f (rowAt xs i.val)) = val f p := by
  induction p with
  | nil => simp [coefficient,val]
  | cons e t ih =>
    rcases e with ⟨w,a⟩
    have he : ∃ u ∈ xs, w.Perm u := h (w,a) (List.mem_cons_self ..)
    have a1 := single he hd a f
    have a2 := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [coefficient,val,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at a2 ⊢
    rw [a1,a2]

theorem Listed.append (h : Listed xs p) (g : Listed xs q) :
    Listed xs (p++q) := fun x hx => (List.mem_append.mp hx).elim (h x) (g x)

end Poly

theorem basic (m : ℕ) (z : Region) : standard.Enumerates basicMask (order (m+1) z) := by
  rw [order]
  split_ifs
  · exact starBase_complete.below mask_extension
  · exact bulkBase_complete
  · exact starWide_complete.below mask_extension
  exact bulkWide_complete

theorem extra (m : ℕ) (h : marked z) :
    standard.Enumerates markedMask (order (m+1) z) := by
  rw [order,h,ite_eq_left rfl,ite_eq_left rfl]
  split
  · exact starBase_complete
  exact starWide_complete

theorem Scanned.listed {t : List (Term Entry)} {b : ℕ} {xs : List Column}
    (h : Scanned standard b t) (e : standard.Enumerates b xs) (s : Scalar → ℝ) :
    ∀ x ∈ t.map (expanded s), Poly.Listed xs x := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact fun v hv => e ((h y hy).span s v hv)

theorem Scanned.evaluated {t : List (Term Entry)} {b : ℕ}
    (h : Scanned standard b t) (v : Wire.Vars) (a : Wire.Area) (z : Region) (f : Key → ℝ) :
    (t.map (expanded (numeric v a z))).map (Poly.val f) = t.map (run v a z f) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact (h x hx).ok _ _

#print axioms Poly.locate
#print axioms Poly.Listed.eval
#print axioms basic
#print axioms extra
#print axioms Scanned.evaluated
end Erdos1020.Slice.Traces.Moments.Code
