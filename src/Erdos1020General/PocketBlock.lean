import Erdos1020General.PocketResolve

/-! Nonnegative combinations on selected principal minors, using the original block offsets. -/

namespace Erdos1020.Pocket

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

open Certificate Finset

def starts (o : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | d :: ds => (o,d) :: starts (o+Certificate.tri d) ds

theorem principal {a : ℕ → ℝ} {ds : List ℕ} (h : Valid a o ds)
    (e : (i,d) ∈ starts o ds) : Positive (matrix a i d) := by
  induction ds generalizing o with
  | nil => simp [starts] at e
  | cons u t ih =>
    rw [starts,List.mem_cons] at e
    rcases e with e|e
    · cases e; exact h.1
    exact ih h.2 e

theorem first {a : ℕ → ℝ} (p : Positive (matrix a i d)) (h : 0 < d) :
    0 ≤ a i := by
  have g := p (fun u => if u = (⟨0,h⟩ : Fin d) then 1 else 0)
  simpa [form,ite_mul,matrix,position,Certificate.tri] using g

theorem two {a : ℕ → ℝ} {x y w : ℝ} (p : Positive (matrix a i 2))
    (hx : 0 < x) (h : y*y ≤ 4*x*w) :
    0 ≤ x * a i + y * a (i+1) + w * a (i+2) := by
  have l := p ![2*x,y]
  have r := p ![0,1]
  norm_num [form,Fin.sum_univ_succ,matrix,position,Certificate.tri] at l r
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 4*x by positivity)
  linarith only [l,mul_nonneg (sub_nonneg.mpr h) r]

abbrev Orders := List (ℕ × ℤ)

noncomputable def total (a : ℕ → ℝ) (l : Orders) :=
  (l.map fun q => (q.2:ℝ) * a q.1).sum

inductive Factor where
  | single (i d : ℕ) (x : ℤ)
  | pair (i : ℕ) (x y w : ℤ)

def Factor.orders : Factor → Orders
  | single i _ x => [(i,x)]
  | pair i x y w => [(i,x),(i+1,y),(i+2,w)]

def Factor.good (v : List (ℕ × ℕ)) : Factor → Bool
  | single i d x => decide ((i,d) ∈ v ∧ 0 < d ∧ 0 ≤ x)
  | pair i x y w => decide ((i,2) ∈ v ∧ 0 < x ∧ y*y ≤ 4*x*w)

theorem Factor.nonneg {a : ℕ → ℝ} {ds : List ℕ} (h : Valid a o ds)
    {t : Factor} (e : t.good (starts o ds) = true) : 0 ≤ total a t.orders := by
  cases t with
  | single i d x =>
    obtain ⟨k,b,c⟩ := of_decide_eq_true e
    simpa [total,orders] using mul_nonneg (show (0:ℝ) ≤ x by exact_mod_cast c)
      (first (principal h k) b)
  | pair i x y w =>
    obtain ⟨k,b,c⟩ := of_decide_eq_true e
    simpa [total,orders,add_assoc] using two (principal h k)
      (show (0:ℝ) < x by exact_mod_cast b)
      (show (y:ℝ)*y ≤ 4*x*w by exact_mod_cast c)

def orders (f : List Factor) : Orders := f.flatMap Factor.orders

theorem nonneg {a : ℕ → ℝ} {ds : List ℕ} (h : Valid a o ds)
    {l : List Factor} (e : l.all (Factor.good (starts o ds)) = true) :
    0 ≤ total a (orders l) := by
  induction l with
  | nil => simp [total,orders]
  | cons f l ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    simpa [orders,total] using add_nonneg (Factor.nonneg h e.1) (ih e.2)

#print axioms principal
#print axioms first
#print axioms two
#print axioms Factor.nonneg
#print axioms nonneg
end Erdos1020.Pocket
