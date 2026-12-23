import Erdos1020General.RankQuote
import Erdos1020General.OuterWire

/-! Check the finite list of knots from the constant tail back to the first price. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Curve

structure Rate (α : Type) where
  c : α
  h : α
  m : α
  g : α
  a : α
  k : α

def Rate.read (z : Rate Wire) : Rate ℝ :=
  ⟨z.c.value,z.h.value,z.m.value,z.g.value,z.a.value,z.k.value⟩


structure Knot (α : Type) where
  z : α
  p : α
  q : α

def Knot.read (z : Knot Wire) : Knot ℝ :=
  ⟨z.z.value,z.p.value,z.q.value⟩


open scoped Arithmetic in
def edge (r : Rate Wire) (s t : Knot Wire) : Check :=
  (t.z =ₒ r.c+r.h*s.z) &&ₒ (0 ≤ₒ s.z) &&ₒ (s.z <ₒ t.z) &&ₒ
  (t.q ≤ₒ s.q) &&ₒ (s.p =ₒ t.p+(t.z-s.z)*s.q) &&ₒ
  (1 ≤ₒ s.z*s.p+(r.m+r.g*sqr s.z)*s.q)

open scoped Arithmetic in
def atEnd (s : Knot Wire) : Check :=
  (s.q =ₒ 0) &&ₒ (0 ≤ₒ s.p) &&ₒ (1 ≤ₒ s.z*s.p)

def listOk (r : Rate Wire) (s : Knot Wire) : List (Knot Wire) → Bool
  | [] => (atEnd s).code
  | t :: ts => (edge r s t).code && listOk r t ts

theorem chain (r : Rate Wire) (d : Caps r.c.value r.h.value r.m.value r.g.value)
    (s : Knot Wire) (ts : List (Knot Wire)) (h : listOk r s ts = true) :
    Has r.c.value r.h.value r.m.value r.g.value s.z.value s.p.value s.q.value := by
  induction ts generalizing s with
  | nil =>
    obtain ⟨eq,u,e⟩ := (atEnd s).sound h
    change s.q.value = 0 at eq
    rw [eq]
    exact end_line u e
  | cons t ts ih =>
    rw [listOk, Bool.and_eq_true] at h
    obtain ⟨ba,an,lt,ord,pay,e⟩ := (edge r s t).sound h.1
    change s.p.value = t.p.value + (t.z.value - s.z.value)*s.q.value at pay
    change 1 ≤ amount r.m.value r.g.value s.z.value s.p.value s.q.value at e
    rw [pay] at e ⊢
    exact prepend d ba an lt ord e (ih t h.2)

open scoped Arithmetic in
def features (r : Rate Wire) (s : Knot Wire) : Check :=
  (0 <ₒ r.c) &&ₒ (0 <ₒ r.h) &&ₒ (0 <ₒ r.m) &&ₒ
  (0 ≤ₒ r.g) &&ₒ (r.g ≤ₒ 1) &&ₒ ((r.h ≤ₒ 1) ||ₒ (r.g =ₒ 0)) &&ₒ
  (r.m*(r.h-1) ≤ₒ sqr r.c) &&ₒ (0 ≤ₒ r.a) &&ₒ (r.a ≤ₒ s.z) &&ₒ
  (s.z ≤ₒ r.c+r.h*s.z) &&ₒ (0 ≤ₒ r.k) &&ₒ (r.k ≤ₒ r.a*s.p) &&ₒ
  ((r.k ≤ₒ 0) ||ₒ (r.k+r.m*s.q ≤ₒ 1))

structure Rates (r : Rate ℝ) (s : Knot ℝ) : Prop where
  use : Choice r.c r.h r.m r.g s.z r.a r.k s.p s.q
  has : Has r.c r.h r.m r.g s.z s.p s.q

def prices (r : Rate Wire) (s : Knot Wire) (ts : List (Knot Wire)) :=
  (features r s).code && listOk r s ts

theorem rates {r : Rate Wire} {s : Knot Wire} {ts : List (Knot Wire)}
    (h : prices r s ts = true) : Rates r.read s.read := by
  rw [prices,Bool.and_eq_true] at h
  obtain ⟨c,p,m,g,e,o,l,a,u,z,k,t,f⟩ := (features r s).sound h.1
  have cap : Caps r.c.value r.h.value r.m.value r.g.value := ⟨c,p,m,g,e,o,l⟩
  exact ⟨⟨cap,a,u,z,k,t,f⟩,chain r cap s ts h.2⟩

end Test

#print axioms Test.chain
#print axioms Test.rates
end Erdos1020.Slice.Traces.Low
