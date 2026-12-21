import Erdos1020General.DyadSquares

/-! Column sums use exact polynomial products, with each coefficient error paid against a valid norm. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Symbolic Slice.Traces.Moments.Code
noncomputable section

variable {g : Grid} {t : Site g}

def Bounded (t : Site g) (d : ℕ) (m : Mass) (x : ℝ) :=
  Rep t d m.p x ∧ |x| ≤ m.bound

def Captures (t : Site g) (d : ℕ) (a : Ball) (x : ℝ) :=
  a.ok = true → ∃ p, Rep t d a.data p ∧ |(unit:ℝ)*x-p| ≤ a.err

variable {a b : Ball} {p q : Mass}

theorem Rep.weigh {a : Packed} (h : Rep t d a x) :
    Bounded t d (Mass.weigh g.step d a) x := by
  refine ⟨h,?_⟩
  unfold Mass.weigh
  dsimp only
  split
  · rename_i ok
    rw [← h.read ok]
    exact t.bound _
  exact h.bound

namespace Bounded

theorem zero (t : Site g) (d : ℕ) : Bounded t d Mass.zero 0 :=
  ⟨Rep.zero _ _,by simp [Mass.zero]⟩

theorem add (h : Bounded t d p x) (l : Bounded t d q y) :
    Bounded t d (p.add q) (x+y) := by
  refine ⟨h.1.add l.1,?_⟩
  simp only [Mass.add,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add h.2 l.2)

theorem weight (t : Site g) (room : g.step = 1 ∨ d+d < g.step)
    (ds : List ℕ) (h : Hints) (i : ℕ) :
    Bounded t (d+d)
      (Mass.read ((h.weights g.step d ds).map (Mass.weigh g.step (d+d))) i)
      (Hints.atSite t d ds h i) := by
  have v := (Hints.read_weight t d room ds h i).weigh
  rw [Mass.read,Array.getElem?_map]
  unfold Hints.read at v
  cases e : (h.weights g.step d ds)[i]? <;> rw [e] at v <;> exact v

theorem collect {r : Array Mass} {w : ℕ → ℝ}
    (h : ∀ i, Bounded t d (Mass.read r i) (w i)) (l : List ℕ) :
    Bounded t d (Mass.collect r l) (l.map w).sum := by
  induction l with
  | nil => exact zero _ _
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (h i).add ih

theorem times (h : Bounded t d p x) (r : Contains t a y)
    (room : g.step = 1 ∨ d+g.order < g.step) :
    Captures t (d+g.order) (p.times a) (x*y) := by
  intro ok
  obtain ⟨u,hu,b⟩ := r ok
  refine ⟨_,h.1.product hu room,?_⟩
  change _ ≤ ((p.bound*a.err:ℕ):ℝ)
  rw [Nat.cast_mul,mul_left_comm (unit:ℝ),← mul_sub,abs_mul]
  exact mul_le_mul h.2 b (abs_nonneg _) (by positivity)

end Bounded

namespace Captures

theorem zero (t : Site g) (d : ℕ) : Captures t d (Ball.literal 0) 0 := by
  intro _
  refine ⟨0,?_,by simp⟩
  simpa [Ball.literal,Packed.scalar,Packed.zero] using Rep.zero t d

theorem add (h : Captures t d a x) (q : Captures t d b y) :
    Captures t d (a.add b) (x+y) := by
  intro ok
  have e := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,hp,u⟩ := h e.1
  obtain ⟨v,hv,w⟩ := q e.2
  refine ⟨_,hp.add hv,?_⟩
  change _ ≤ ((a.err+b.err:ℕ):ℝ)
  rw [Nat.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add u w)

theorem col {r : Array Mass} {w : ℕ → ℝ} {vs : Array Ball} {palette : Array Frac}
    {s : Point} {D : Bank} (room : g.step = 1 ∨ d+g.order < g.step)
    (h : ∀ i, Bounded t d (Mass.read r i) (w i))
    (q : ∀ i, Contains t (vs[i]?.getD (Ball.literal 0)) (Frac.eval s D (coefficient palette i)))
    (l : List Bunch) :
    Captures t (d+g.order) (column r vs l) (l.map (charge s D palette w)).sum := by
  induction l with
  | nil => exact zero _ _
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons]
    exact ((Bounded.collect h b.rows).times (q b.id) room).add ih

theorem all {s : Point} {D : Bank} {c : Compiled} {l : Layout} {v : Inputs}
    (room : g.step = 1 ∨ d+d+g.order < g.step)
    (q : compile D l.palette = some c) (h : Covers t v s) (ds : List ℕ) (r : Hints) :
    List.Forall₂ (Captures t (d+d+g.order))
      (assemble g d ds r l (coefficients g v c))
      (gathered s D l (Hints.atSite t d ds r)) := by
  have r1 : g.step = 1 ∨ d+d < g.step := by omega
  exact Tape.maps (col room (Bounded.weight t r1 ds r) (coefficient_ok q h)) _

end Captures

end

#print axioms Rep.weigh
#print axioms Bounded.weight
#print axioms Bounded.collect
#print axioms Bounded.times
#print axioms Captures.col
#print axioms Captures.all
end Erdos1020.Dyad
