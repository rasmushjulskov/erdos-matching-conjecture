import Erdos1020General.RuleDifference

/-! All seven polynomial multipliers on the boundary, before and after expansion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

inductive Edge where
  | one | sum | sumSq | gapSq | high | low | mix
  deriving DecidableEq, Repr

def Edge.eval (C J a b : ℝ) : Edge → ℝ
  | .one => 1
  | .sum => a+b
  | .sumSq => (a+b)^2
  | .gapSq => (a-b)^2
  | .high => (C-a)*(C-b)
  | .low => (J+a)*(J+b)
  | .mix => (C-a)*(J+b)+(C-b)*(J+a)

def topCap (n m r : ℕ) (z : Region) :=
  posCap n m r (eLo (m+1) r z) (eHi (m+1) r z)
def baseCap (n m r : ℕ) (z : Region) := negCap n m r (eHi (m+1) r z)

def Book.edge (v : Book n m r) (z : Region) (t : Bool) (p : List ℕ) (k : Edge) :=
  let d := v.difference t p
  let C := topCap n m r z
  let J := baseCap n m r z
  match k with
  | .one => d 1 0
  | .sum => d 2 0
  | .sumSq => d 3 0 + d 2 1
  | .gapSq => d 3 0 - 3*d 2 1
  | .high => C*C*d 1 0 - C*d 2 0 + d 2 1
  | .low => J*J*d 1 0 + J*d 2 0 + d 2 1
  | .mix => 2*J*C*d 1 0 + (C-J)*d 2 0 - 2*d 2 1

theorem Admissible.edge (h : Admissible u z) (t : Bool) (p : List ℕ) (k : Edge) :
    u.book.edge z t p k = u.flow t p
      (fun a b => (b-a)*k.eval (topCap n m r z) (baseCap n m r z) a b) := by
  have a := h.difference t p 1 0 (by decide)
  have b := h.difference t p 2 0 (by decide)
  have c := h.difference t p 3 0 (by decide)
  have d := h.difference t p 2 1 (by decide)
  cases k <;> simp only [Book.edge,a,b,c,d,flow_scale,flow_sub,flow_add]
  all_goals
    apply congrArg (u.flow t p)
    funext x y
    simp only [Edge.eval,cross]
    ring

theorem Admissible.caps (h : Admissible u z) (i : Fin n) :
    -baseCap n m r z ≤ u.c i ∧ u.c i ≤ topCap n m r z := by
  obtain ⟨l,g,_⟩ := box_endpoints h.region
  have a := h.frame.region_caps h.line l g i
  exact ⟨a.1,a.2.1.trans a.2.2⟩

theorem Edge.symm (k : Edge) (C J a b : ℝ) : k.eval C J a b = k.eval C J b a := by
  cases k <;> simp only [eval] <;> ring

def Edge.allowed : Edge → Prop
  | .sum => False
  | _ => True

theorem Edge.nonneg (k : Edge) (hk : k.allowed) {C J a b : ℝ} (ha : -J ≤ a ∧ a ≤ C)
    (hb : -J ≤ b ∧ b ≤ C) : 0 ≤ k.eval C J a b := by
  have x := sub_nonneg.mpr ha.2
  have y := sub_nonneg.mpr hb.2
  have v := neg_le_iff_add_nonneg'.mp ha.1
  have w := neg_le_iff_add_nonneg'.mp hb.1
  cases k with
  | sum => exact False.elim hk
  | high => exact mul_nonneg x y
  | low => exact mul_nonneg v w
  | mix => exact add_nonneg (mul_nonneg x w) (mul_nonneg y v)
  | one => exact zero_le_one
  | gapSq | sumSq => exact sq_nonneg _

def Edge.kernel (k : Edge) (u : Setup n m r) (z : Region) : Kernel n :=
  fun _ i j => k.eval (topCap n m r z) (baseCap n m r z) (u.c i) (u.c j)

theorem Admissible.edge_sign (h : Admissible u z) {ι : Type*} [Fintype ι]
    (k : Edge) (hk : k.allowed) (t : Bool) (F : ι → Kernel n) (sym : ∀ i, Sym (F i)) :
    Positive (boundary r u.H u.c (u.factor t) (k.kernel u z) F) := by
  have hr := h.frame.hr
  have g := h.line.boundary_test h.frame.hm (by omega) h.frame.ground h.previous.rows F
  have s : Boundary r u.H u.c (u.factor t) F := by
    cases t
    · exact g.2
    exact g.1
  exact s (k.kernel u z) (fun _ i j => k.symm _ _ _ _)
    (fun _ i j => k.nonneg hk (h.caps i) (h.caps j)) sym

#print axioms Admissible.edge
#print axioms Admissible.caps
#print axioms Edge.nonneg
#print axioms Admissible.edge_sign
end Erdos1020.Slice.Traces.Moments
