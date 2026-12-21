import Erdos1020General.SymbolBundle
import Erdos1020General.SymbolInput

/-! The sparse regrouping preserves the entire weighted sum for any real weights. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable section

def weighted (w : ℕ → ℝ) (l : List ℝ) :=
  (l.zipIdx.map fun x => w x.2 * x.1).sum

def amount (s : Point) (D : Bank) (u w : ℕ → ℝ) (x : Cell) :=
  w x.1 * costAt s D u x.2

def charge (s : Point) (D : Bank) (v : Array Frac) (w : ℕ → ℝ) (b : Bunch) :=
  (b.rows.map w).sum * Frac.eval s D (coefficient v b.id)

def gathered (s : Point) (D : Bank) (t : Layout) (w : ℕ → ℝ) : List ℝ :=
  t.cols.toList.map fun bs => (bs.map (charge s D t.palette w)).sum

theorem distribute {g : α → List β} {v : β → ℝ} {a : α → ℝ}
    (l : List α) (h : ∀ i, ((g i).map v).sum = a i) :
    ((l.flatMap g).map v).sum = (l.map a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,h,ih,List.map_cons,List.sum_cons]

theorem outside {g a : α → ℝ} (l : List α) (c : ℝ)
    (h : ∀ i, g i = c * a i) : (l.map g).sum = c * (l.map a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,h,ih,mul_add]

variable (s : Point) (D : Bank) (u w : ℕ → ℝ)

theorem by_row (l : List Line) :
    ((flatten l).map (amount s D u w)).sum = weighted w (l.map (score s D u)) := by
  unfold flatten weighted
  rw [List.zipIdx_map,List.map_map]
  apply distribute
  rintro ⟨a,i⟩
  simp only [Function.comp_apply,Prod.map,id,List.map_map,score]
  exact outside a (w i) (fun _ => rfl)

theorem by_column (t : Layout) :
    ((restore t).map (amount s D u w)).sum = weighted u (gathered s D t w) := by
  unfold restore gathered weighted
  rw [List.zipIdx_map,List.map_map]
  apply distribute
  rintro ⟨bs,j⟩
  simp only [Function.comp_apply,Prod.map,id]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,
      mul_add]
    congr 1
    unfold charge present
    rw [List.map_map,mul_left_comm,mul_comm (List.sum _)]
    apply outside
    intro i
    simp only [Function.comp_apply,amount,costAt]
    ring

theorem checked_layout {l : List Line} {t : Layout} (e : pack n l = some t) :
    t.cols.size = n ∧ (flatten l).Perm (restore t) := by
  unfold pack at e
  dsimp only at e
  split at e
  · rename_i h; cases e
    refine ⟨h.1,?_⟩
    have eq := of_decide_eq_true h.2
    exact (Sequence.sort_perm _ _).symm.trans (eq.symm ▸ Sequence.sort_perm _ _)
  contradiction

theorem regroup {l : List Line} {t : Layout} (e : pack n l = some t) :
    weighted w (l.map (score s D u)) = weighted u (gathered s D t w) := by
  rw [← by_row,← by_column]
  exact ((checked_layout e).2.map _).sum_eq

end

def active (a : Wire.Area) (z : Region) : Option Layout :=
  (converted a z).bind (pack (width z))

theorem active_ok {t : Layout} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (e : active (Wire.area m r) z = some t) (w : ℕ → ℝ) (f : Key → ℝ) :
    weighted w (program m r z f) = weighted (coordinate m z f)
      (gathered (target (exactInputs m r)) (reversed Gate.bank) t w) := by
  obtain ⟨l,h,g⟩ := Option.bind_eq_some_iff.mp e
  rw [← converted_ok hm hr h f]
  exact regroup _ _ _ _ g

#print axioms by_row
#print axioms by_column
#print axioms checked_layout
#print axioms regroup
#print axioms active_ok
end Erdos1020.Symbolic
