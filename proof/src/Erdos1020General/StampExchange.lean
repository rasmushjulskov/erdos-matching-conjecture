import Erdos1020General.StampTwenty

/-! Reordering the coefficient groups within one column preserves the
entire integer score. The permutation may differ from column to column.
The ordering of columns, coefficient numbers and the compiled table stay fixed. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad

namespace Exchange

def ordered (l : List Bunch) : List Bunch :=
  Sequence.sort l fun a b => decide (a.id ≤ b.id)

theorem perm (l : List Bunch) : (ordered l).Perm l :=
  Sequence.sort_perm _ _

private theorem swap (a b c : Ball) : a.add (b.add c) = b.add (a.add c) := by
  simp only [Ball.add,Packed.add,add_left_comm,Bool.and_left_comm]

theorem column_perm (w : Array Mass) (v : Array Ball) {x y : List Bunch} (e : x.Perm y) :
    Dyad.column w v x = Dyad.column w v y := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [Dyad.column,List.foldr_cons] at ih ⊢; rw [ih]
  | swap => exact swap _ _ _
  | trans _ _ left right => exact left.trans right

end Exchange

structure Exchange (l r : Layout) : Prop where
  palette : l.palette = r.palette
  columns : l.cols.toList.map Exchange.ordered = r.cols.toList.map Exchange.ordered

namespace Exchange
variable {l r : Layout} {a : Wire.Area} {z : Region} {m n : ℕ}

theorem symm (h : Exchange l r) : Exchange r l := ⟨h.palette.symm,h.columns.symm⟩

theorem same {α : Type} (h : Exchange l r) (f : List Bunch → α)
    (s : ∀ {x y}, List.Perm x y → f x = f y) :
    l.cols.toList.map f = r.cols.toList.map f := by
  have g : f ∘ ordered = f := funext fun x => s (perm x)
  have e := congrArg (List.map f) h.columns
  simpa only [List.map_map,g] using e

theorem assembled (e : Exchange l r) (g : Grid) (d : ℕ) (ds : List ℕ)
    (h : Hints) (v : Array Ball) :
    Dyad.assemble g d ds h l v = Dyad.assemble g d ds h r v :=
  e.same _ (column_perm _ _)

theorem computation (e : Exchange l r) (p : Spot) (ds : List ℕ) (den : ℕ)
    (caps : Array ℕ) (c : Compiled) (h : Hints) :
    p.score ds den caps l c h = p.score ds den caps r c h := by
  simp only [Spot.score,Test.run,e.assembled]

theorem read (e : Exchange l r) (ds : List ℕ) (den : ℕ) (caps : Array ℕ) (c : Compiled) :
    (Table.mk l c ds den caps).read = (Table.mk r c ds den caps).read := by
  funext p bytes
  simp only [Table.read,Table.score,e.computation]

theorem tables (e : Exchange l r) {T U : Table} (q : Recipe a z l T) (p : Recipe a z r U) :
    T.read = U.read := by
  obtain ⟨c,hc,rfl⟩ := q
  obtain ⟨d,hd,rfl⟩ := p
  rw [e.palette,hd] at hc
  obtain rfl := Option.some.inj hc
  exact e.read _ _ _ _

theorem gathered_eq (e : Exchange l r) (s : Point) (D : Bank) (w : ℕ → ℝ) :
    gathered s D l w = gathered s D r w := by
  unfold gathered
  rw [e.palette]
  exact e.same _ fun h => (h.map _).sum_eq

theorem aligned (e : Exchange l r) (b : Aligned a z l) : Aligned a z r := by
  intro m n hm hn ha v f
  rw [← e.gathered_eq]
  exact b hm hn ha v f

theorem strict (e : Exchange l r) (s : Strict m n z l) : Strict m n z r := by
  obtain ⟨w,h,g⟩ := s
  refine ⟨w,h,fun y eq lo cap => ?_⟩
  rw [← e.gathered_eq]
  exact g y eq lo cap

end Exchange

#print axioms Exchange.column_perm
#print axioms Exchange.read
#print axioms Exchange.tables
#print axioms Exchange.aligned
#print axioms Exchange.strict
end Erdos1020.Stamp
