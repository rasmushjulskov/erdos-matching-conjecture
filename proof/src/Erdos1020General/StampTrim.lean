import Erdos1020General.StampTwenty
import Erdos1020General.DyadStatement

/-! Combine whole-domain analytic exclusions with the unchanged per-piece proofs.
Every numerical piece crossing an analytic boundary is kept. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket
variable {m r b j n : ℕ} {a : Dyad.Span} {p : Spot} {z : Region}

/-- The integer reciprocal interval lies above the ceiling of the inverse
of its upper endpoint. Handle a zero endpoint without dividing by it. -/
def start (a : Dyad.Span) : ℕ := max 24 ((a.d + a.c - 1) / a.c)

theorem lower (h : a.holds n) (hn : 24 ≤ n) : start a ≤ n := by
  apply max_le hn
  by_cases f : a.c = 0
  · simp [f]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < a.c), Nat.succ_mul, Nat.mul_comm n]
  have e := h.2
  omega

def upper (a : Dyad.Span) (b : ℕ) := decide (a.b < a.a * (b+1))

theorem below (h : a.holds n) (e : upper a b = true) : n ≤ b := by
  have v := of_decide_eq_true e
  by_contra! w
  exact (not_lt_of_ge ((Nat.mul_le_mul_left _ w).trans h.1)) v

def left : Spot → ℕ
  | .fixed j _ | .vertical j _ => j
  | .horizontal _ a | .corner a _ => start a

def bottom : Spot → ℕ
  | .fixed _ j | .horizontal j _ => j
  | .vertical _ a | .corner _ a => start a

def top (b : ℕ) : Spot → Bool
  | .fixed _ j | .horizontal j _ => decide (j ≤ b)
  | .vertical _ a | .corner _ a => upper a b

theorem limits (h : Applies p m r) :
    left p ≤ m ∧ bottom p ≤ r ∧ ∀ b, top b p = true → r ≤ b := by
  cases p with
  | fixed i j =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨le_rfl, le_rfl, fun _ e => of_decide_eq_true e⟩
  | horizontal j a =>
    obtain ⟨u,rfl,d⟩ := h
    exact ⟨lower d u, le_rfl, fun _ e => of_decide_eq_true e⟩
  | vertical i a =>
    obtain ⟨u,rfl,d⟩ := h
    exact ⟨le_rfl, lower d u, fun _ => below d⟩
  | corner a c =>
    exact ⟨lower h.2.2.1 h.1, lower h.2.2.2 h.2.1, fun _ => below h.2.2.2⟩

structure Band where
  rows : ℕ
  rank : ℕ
  last : Option ℕ

def Band.contains (d : Band) (m r : ℕ) :=
  d.rows ≤ m ∧ d.rank ≤ r ∧ ∀ i, d.last = some i → r ≤ i

def Band.covers (d : Band) (p : Spot) :=
  decide (d.rows ≤ left p ∧ d.rank ≤ bottom p) &&
    match d.last with
    | none => true
    | some i => top i p

theorem Band.covers_at {d : Band} (h : Applies p m r) (e : d.covers p = true) :
    d.contains m r := by
  obtain ⟨l,u,v⟩ := limits h
  rw [covers,Bool.and_eq_true] at e
  obtain ⟨nn,f⟩ := e
  obtain ⟨mm,rr⟩ := of_decide_eq_true nn
  refine ⟨mm.trans l,rr.trans u,?_⟩
  intro i hi
  rw [hi] at f
  exact v i f

abbrev Chart := Region → List Band

def retain (c : Chart) (z : Region) (p : Spot) := !(c z).any (fun b => b.covers p)

def pieces (c : Chart) (z : Region) := (Shorter.todo z).filter (retain c z)

noncomputable section

def Proven (c : Chart) :=
  ∀ z, z ≠ Region.high → ∀ d ∈ c z, ∀ {m r}, 2 ≤ m → 3 ≤ r → Band.contains d m r →
    ∀ u : Setup ((m+1)*r-1) m r, ¬ Admissible u z

def Tests (c : Chart) := ∀ z, z ≠ Region.high → ∀ p ∈ pieces c z, Done z p

theorem complete {c : Chart} (a : Proven c) (t : Tests c) : Shorter.Tests := by
  intro z hz p hp
  by_cases v : (c z).any (fun b => b.covers p) = true
  · obtain ⟨d,h,e⟩ := List.any_eq_true.mp v
    intro m r hm hr w
    exact a z hz d h hm hr (Band.covers_at w e)
  exact t z hz p (List.mem_filter.mpr ⟨hp,by simp [retain,v]⟩)

theorem solve {c : Chart} (a : Proven c) (t : Tests c) : AnalyticInput :=
  (complete a t).complete.complete.analytic

theorem problem {c : Chart} (a : Proven c) (t : Tests c) : Problem :=
  (solve a t).problem

end

#print axioms lower
#print axioms limits
#print axioms Band.covers_at
#print axioms complete
#print axioms solve
#print axioms problem
end Erdos1020.Stamp.Trim
