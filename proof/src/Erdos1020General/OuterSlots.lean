import Erdos1020General.OuterVerdict

/-! A chain of intervals for the lower singleton probability, with one constant quadratic test per interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

structure Window (α : Type) where
  R : α
  I : α
  E : α
  F : α
  S : α
  W : α
  last : α
  eta : α

def limits (b : Window Wire) : Window ℝ :=
  ⟨b.R.value,b.I.value,b.E.value,b.F.value,b.S.value,b.W.value,b.last.value,b.eta.value⟩

structure Fees (b : Window ℝ) (x h : ℝ) : Prop where
  pos : 0 ≤ h
  last : h ≤ b.last
  cost : (1-b.F+b.R*b.F/b.I)*x ≤ b.S
  pair : ∀ l : ℝ, 0 ≤ l → l ≤ h →
    (1-b.E)*x+b.E*l/(b.W*b.I) ≤ b.S ∨ (1-b.F)*x+b.F*l/(b.W*b.I) ≤ b.S

structure Slot where
  hi : Wire
  P : Wire
  c : EndTest.Choice Wire

section
open scoped Arithmetic

def priceTest (b : Window Wire) (l P : Wire) : Check :=
  let a := 1-b.F+b.R*b.F/b.I
  (0 <ₒ a &&ₒ b.S ≤ₒ a*P) ||ₒ
   (b.E <ₒ 1 &&ₒ b.F <ₒ 1 &&ₒ b.S ≤ₒ (1-b.E)*P+b.E*l/(b.W*b.I) &&ₒ
      b.S ≤ₒ (1-b.F)*P+b.F*l/(b.W*b.I))

def step (q : Quota Wire) (b : Window Wire) (l : Wire) (z : Slot) : Check :=
  let g := b.eta+z.hi
  0 ≤ₒ z.hi &&ₒ 0 ≤ₒ g &&ₒ g ≤ₒ 1 &&ₒ priceTest b l z.P &&ₒ checkEnd q z.P g z.c

def chain (q : Quota Wire) (b : Window Wire) (l : Wire) : List Slot → Bool
  | [] => (b.last ≤ₒ l).code
  | z::zs => (step q b l z).code && chain q b z.hi zs

def run (q : Quota Wire) (b : Window Wire) (zs : List Slot) := chain q b 0 zs
end

variable {b : Window Wire} {q : Quota Wire} {x h : ℝ} {zs : List Slot} {l P : Wire}

theorem price_ok (t : Fees (limits b) x h) (p : 0 ≤ l.value) (u : l.value ≤ h)
    (e : (priceTest b l P).claim) : x ≤ P.value := by
  rcases e with ⟨v,f⟩|⟨a,c,j,k⟩
  · exact le_of_mul_le_mul_left (t.cost.trans f) v
  rcases t.pair l.value p u with i|i
  · exact le_of_mul_le_mul_left (le_of_add_le_add_right (i.trans j)) (sub_pos.mpr a)
  · exact le_of_mul_le_mul_left (le_of_add_le_add_right (i.trans k)) (sub_pos.mpr c)

def Offered (q : Quota ℝ) (b : Window ℝ) (x h : ℝ) :=
  ∃ (P g : ℝ) (c : EndTest.Choice ℝ), x ≤ P ∧ b.eta+h ≤ g ∧ 0 ≤ g ∧ g ≤ 1 ∧
    EndTest.Verdict q P g c

theorem chain_ok (t : Fees (limits b) x h) (p : 0 ≤ l.value) (u : l.value ≤ h)
    (e : chain q b l zs = true) (start : l.value < b.last.value) :
    Offered (values q) (limits b) x h := by
  induction zs generalizing l with
  | nil =>
    have v := (weak b.last l).sound e
    exact (start.not_ge v).elim
  | cons z zs ih =>
    rw [chain,Bool.and_eq_true] at e
    obtain ⟨a,c,d,f,g⟩ := (step q b l z).sound e.1
    rcases le_or_gt h z.hi.value with w|w
    · exact ⟨_,_,_,price_ok t p u f,add_le_add le_rfl w,c,d,verdict g⟩
    exact ih a w.le e.2 (w.trans_le t.last)

open scoped Arithmetic in
theorem run_ok (t : Fees (limits b) x h) (e : run q b zs = true)
    (v : 0 < b.last.value) : Offered (values q) (limits b) x h := by
  exact chain_ok (l := (0 : Wire)) t le_rfl t.pos e v

end Test

#print axioms Test.price_ok
#print axioms Test.run_ok
end Erdos1020.Slice.Traces.Outer
