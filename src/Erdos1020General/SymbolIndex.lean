import Erdos1020General.SymbolMatrix
import Erdos1020General.SymbolRoute

/-! Resolve product words to positions and check every lookup against the full list. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- The hash table is used for lookup speed. The check compares the entire
word with the list at the suggested position. -/
abbrev Routing := Lookup Word ℕ
abbrev Line := Terms ℕ Frac

def columns (k : ℕ) (z : Region) := ((products k z).map sorted).toArray
def routes (c : Array Word) : Routing := Lookup.ofList c.toList.zipIdx

def priced (c : Array Word) (d : Routing) (x : Word × Frac) : Option (ℕ × Frac) :=
  let i := d.getD x.1 0
  if c[i]? = some x.1 then some (i,x.2) else none

def resolve (c : Array Word) (l : List Form) : Option (List Line) :=
  let d := routes c
  l.mapM (List.mapM (priced c d))

def indexed (m r : ℕ) (z : Region) :=
  (assemble (table m r z)).bind (resolve (columns (m+1) z))

noncomputable def costAt (s : Point) (D : Bank) (u : ℕ → ℝ) (x : ℕ × Frac) :=
  u x.1 * Frac.eval s D x.2

noncomputable def score (s : Point) (D : Bank) (u : ℕ → ℝ) (l : Line) :=
  (l.map (costAt s D u)).sum

theorem travel {l : List α} {t : List β} {f : α → Option β} {u : α → K} {v : β → K}
    (h : ∀ x y, f x = some y → v y = u x) (ok : l.mapM f = some t) :
    t.map v = l.map u := by
  induction l generalizing t with
  | nil => simp at ok; simp [← ok]
  | cons a l ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨b,hb,q,hq,rfl⟩ := ok
    rw [List.map_cons,List.map_cons,h a b hb,ih hq]

theorem priced_ok {d : Routing} {x : Word × Frac} {y : ℕ × Frac}
    (g : priced (columns (m+1) z) d x = some y)
    (s : Point) (D : Bank) (f : Key → ℝ) :
    costAt s D (coordinate m z f) y = evalWord f x.1 * Frac.eval s D x.2 := by
  unfold priced at g
  dsimp only at g
  split at g
  · rename_i e; cases g
    simp only [columns,List.getElem?_toArray,List.getElem?_map] at e
    obtain ⟨w,hw,eq⟩ := Option.map_eq_some_iff.mp e
    simp only [costAt,coordinate,← at_decode,wordAt,hw,Option.getD_some]
    rw [← eq,eval_sorted]
    simp [decode,evalWord,Function.comp_def]
  contradiction

theorem resolve_ok {l : List Form} {t : List Line}
    (g : resolve (columns (m+1) z) l = some t)
    (s : Point) (D : Bank) (f : Key → ℝ) :
    t.map (score s D (coordinate m z f)) = l.map (Form.eval s D f) := by
  apply travel _ g
  intro u v e
  exact congrArg List.sum (travel (fun _ _ q => priced_ok q s D f) e)

theorem indexed_ok {t : List Line} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (g : indexed m r z = some t) (f : Key → ℝ) :
    t.map (score (actual m r) Gate.bank (coordinate m z f)) = program m r z f := by
  obtain ⟨l,e,h⟩ := Option.bind_eq_some_iff.mp g
  rw [resolve_ok h,rows_ok hm hr z e]

#print axioms travel
#print axioms priced_ok
#print axioms resolve_ok
#print axioms indexed_ok
end Erdos1020.Symbolic
