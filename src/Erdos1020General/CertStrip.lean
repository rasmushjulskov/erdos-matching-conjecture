import Mathlib.Data.List.Basic

/-! Cover reciprocal integer arguments by closed rational intervals.
An interval ending the list must reach zero. All comparisons are on
natural numbers, with the positive denominators cleared. -/

namespace Erdos1020.Domains

structure Fraction where
  num : ℕ
  den : ℕ
  deriving Repr

def Fraction.below (a : Fraction) (n : ℕ) := a.num * n ≤ a.den
def Fraction.above (a : Fraction) (n : ℕ) := a.den ≤ a.num * n

theorem Fraction.up {a : Fraction} {m n : ℕ} (h : a.above m) (le : m ≤ n) : a.above n :=
  Nat.le_trans h (Nat.mul_le_mul_left _ le)

theorem Fraction.down {a : Fraction} {m n : ℕ} (h : a.below n) (le : m ≤ n) : a.below m :=
  Nat.le_trans (Nat.mul_le_mul_left _ le) h

structure Segment where
  lo : Fraction
  hi : Fraction
  last : ℕ
  deriving Repr

def Segment.holds (s : Segment) (n : ℕ) := s.lo.below n ∧ s.hi.above n

def valid : ℕ → List Segment → Bool
  | _, [] => false
  | n, s :: rest =>
    decide (0 < s.lo.den ∧ 0 < s.hi.den ∧ s.hi.den ≤ s.hi.num * n) &&
    if s.last == 0 then s.lo.num == 0 && rest.isEmpty
    else decide (n ≤ s.last ∧ s.lo.num * s.last ≤ s.lo.den) && valid (s.last+1) rest

theorem reaches {s : List Segment} {start n : ℕ} (checked : valid start s = true)
    (le : start ≤ n) : ∃ t ∈ s, t.holds n := by
  induction s generalizing start with
  | nil => simp [valid] at checked
  | cons t s ih =>
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at checked
    have right := Fraction.up (a := t.hi) checked.1.2.2 le
    have v := checked.2
    split at v
    · simp only [Bool.and_eq_true,beq_iff_eq] at v
      exact ⟨t,List.mem_cons_self,⟨by simp [Fraction.below,v.1],right⟩⟩
    rw [Bool.and_eq_true,decide_eq_true_eq] at v
    by_cases h : n ≤ t.last
    · exact ⟨t,List.mem_cons_self,⟨Fraction.down (a := t.lo) v.1.2 h,right⟩⟩
    obtain ⟨u,mem,hu⟩ := ih v.2 (by omega)
    exact ⟨u,List.mem_cons_of_mem _ mem,hu⟩

def strips : ℕ → ℕ → List (List Segment) → Bool
  | _, 0, [] => true
  | cut, n+1, l :: ls => valid cut l && strips cut n ls
  | _, _, _ => false

def EachLine (P : ℕ → ℕ → Prop) (start : ℕ) (rows : List (List Segment)) : Prop :=
  ∀ i s, rows[i]? = some s → ∀ t ∈ s, ∀ n : ℕ, t.holds n → P (start+i) n

theorem all_strips {rows : List (List Segment)} {cut start count i n : ℕ}
    (checked : strips cut count rows = true) {P : ℕ → ℕ → Prop}
    (h : EachLine P start rows) (hi : start ≤ i) (limit : i < start+count) (hn : cut ≤ n) :
    P i n := by
  have pick : ∀ j, j < count → ∃ s, rows[j]? = some s ∧ valid cut s = true := by
    clear hi limit h
    induction rows generalizing count with
    | nil =>
      cases count <;> simp [strips] at checked ⊢
    | cons l ls ih =>
      cases count with
      | zero => simp
      | succ count =>
        rw [strips,Bool.and_eq_true] at checked
        rintro (_|j) hj
        · exact ⟨l,rfl,checked.1⟩
        exact ih checked.2 j (by omega)
  obtain ⟨s,e,v⟩ := pick (i-start) (by omega)
  obtain ⟨t,mem,he⟩ := reaches v hn
  simpa only [Nat.add_sub_of_le hi] using h _ _ e t mem n he

#print axioms reaches
#print axioms all_strips
end Erdos1020.Domains
